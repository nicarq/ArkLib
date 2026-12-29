from nprior import (
    PROFILES,
    Counter,
    D,
    L,
    cache,
    ceil,
    exp,
    ln,
    lower,
    make,
    root,
    spec,
    weight,
)
from nweighted import chw, dtrace, logd


def highbound(w, subset, ymax):
    wc = Counter(max(w(48 * c + 32 + i) for i in range(16)) for c in subset)
    wh = sum(w(48 * c + 32 + i) for c in subset for i in range(16))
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
    highcost = [
        (
            b,
            highnum
            * max(0, max(b * t * t - (256 * t - 136) ** 2 for t in range(1, 9))),
        )
        for b in range(35000, 65001, 250)
    ]

    @cache
    def at(p):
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
        return high

    return at


def blocks(a):
    prior, end = make(a)
    a = tuple(map(D, a))

    def w(i):
        j = (3 * i + 2) % 512
        return a[0 if j < 80 else 1 if j < 240 else 2]

    def z(d, skip):
        return Counter(
            w(48 * c + 16 * d + i)
            for c in range(256)
            if (129 <= c <= 140) == skip
            for i in range(16)
        )

    def hist(l, h):
        return Counter(w(i) for i in range(l, h))

    ymax = max(a)
    allh = highbound(w, range(256), ymax)
    other = [
        highbound(w, [i for i in range(256) if (48 * i + 32) // 1024 % 3 == g], ymax)
        for g in range(3)
    ]
    fixed = [hist(14400, 15776), hist(29920, 30048), hist(30080, 30112)]
    fs = sum(chw(c, spec, ymax * 5000 * 40, 170 * L, 40) for c in fixed)
    raw = Counter(
        tuple(sorted(hist(i, i + 128).items()))
        for i in range(15808, 29888, 128)
        if i // 1024 not in range(24, 29)
    )

    def W(l, h):
        return weight(hist(l, h))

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
    bad = weight(z(0, True)) + weight(z(1, True))
    geom = Counter(
        max(w(48 * c + i), w(48 * c + i + 16))
        for c in range(256)
        if not 129 <= c <= 140
        for i in range(16)
    )
    old = weight(geom) * 224 * D("50.191") + root(
        115 * 31 * 416 * 128**2 * sum(u * u * n for u, n in geom.items()) / 2
    )
    true = z(1, False)
    mid = weight(true) * 224 * D("28.692") + root(
        115 * 31 * 416 * 64**2 * sum(u * u * n for u, n in true.items()) / 2
    )
    low = chw(dtrace(z(0, False)), logd, ymax * 100 * 60, D("115.001"), 60)
    gain = max(0, int((old - mid - low) * 224) - 2)

    @cache
    def at(i):
        A, B, T, V = prior(i)
        p = (i + 4) * L
        H = max(v(p) for v in other)
        rawcap = (
            2
            * sum(
                n * chw(dict(c), spec, ymax * 5000 * 40, p + 13 * L, 40)
                for c, n in raw.items()
            )
            + 2 * fs
        )
        low = 2 * chw(z(0, False), spec, ymax * 5000 * 80, p + 6 * L + D(".001"), 80)
        reg0 = z(0, False)
        oldlow = 2 * max(
            min(
                (
                    p
                    + cost * L
                    + D(".001")
                    + sum(
                        n * lower(D(j) * u / (4760 * 100 * ymax), m) / 16
                        for u, n in reg0.items()
                    )
                )
                * (4760 * 100 * ymax * 16)
                / j
                for j in range(1, 100)
            )
            for cost, m in ((1, 57), (7, 17))
        )
        az = A + 1 - int(rawcap)
        diff = max(0, int(oldlow - low) - 2)
        az -= diff
        A -= diff
        left, right = weight(z(0, True)), weight(z(1, True))
        lowbad = 2 * left * chw({1: 1}, spec, 5000 * 100, p + 6 * L + D(".001"), 100)
        affected = B + 1 - int(fo + 112 * allh(p))
        mixed = min(affected, lowbad + 1432804 * right)
        if affected < 1432804 * bad:
            spect = min(affected, lowbad + 2 * 818745 * right)
        else:
            spect = lowbad + 2 * 818745 * right
        ordinary = az + spect
        high = root(112 * H)
        clip = 112 * allh(p) + mixed
        if 128 * H >= ordinary:
            clip = min(clip, (high + root(D(17) * ordinary / 24)) ** 2 - az)
        B = min(B, max(ceil(fo), ceil(fo + clip + 4)))
        return A, B, T - gain, V

    at.nonresponse_cap = ceil(fo)
    return at, end


@cache
def params(idx):
    return blocks(PROFILES[idx])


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

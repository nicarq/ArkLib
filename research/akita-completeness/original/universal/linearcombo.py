from rawcaps import bins, hconst
from rawlinear import F, a, cache, ceil, ex, grid, logup, opening, suffix, up, zprice
from renyiphase import cov, images, phases, s, schur

assert __debug__


def phi(x):
    assert 0 < x < 1
    return logup(1 / (1 - x)) / x


@cache
def high_table(v, h, f, O, Z, D, k0, k1):
    x = 2 * a * s * 1252 * 10**6 / h
    y = x * (1 + 1 / D)
    total = F(0)
    for k, (hz, lz) in enumerate(bins(), 1):
        if not k0 < k <= k1:
            continue
        p = 2 * a * s * (lz + 112 * hz) / v
        q = 2 * a * s * 3170 * 10**6 / v
        b = max(51500, ceil(y + p * (1 + 1 / Z) + q * (1 + 1 / O)))
        m = s * (224 * 1024 * hconst(b) + F("58.8") * 80300000 * phi(x / b)) / b
        m += s * F("58.8") * (99800000 + hz) * phi((p + q) / (b - y)) / (b - y)
        delta = m / (f * v) + min(0, F("1.694") - k)
        total += ex(delta / 64) ** 64
    return up(v * f * (logup(max(1, total * ex(F(80, 64)) ** 64)) - 80))


def high_terms(L, v, h, f, O, Z, D):
    t = a * L * L / 2
    to = t * (1 + O) / (v * v)
    tz = t * (1 + Z) / (v * v)
    td = t * (1 + D) / (h * v)
    raw = t * (1 + D) / (h * h)
    late = h * grid(F(45, 8) * raw)
    r = F(9, 16) * to + F(121, 16) * td
    assert grid(2 * r) < 60
    early = v * (grid(r) + suffix(F(13, 16) * td))
    opener = v * (opening(to, 67) + F(".25") * to)
    response = v * (1 - f) * zprice(tz / (1 - f))
    return tuple(up(x) for x in (opener, response, late, early))


def branch(L, m, i, j, r, A, C, verbose=False, phase=phases):
    w, h, r = [F(x, 100) for x in (i, j, r)]
    v = w + h - r
    u = 1 - w - h
    assert 0 < r <= w and 0 <= u <= F(".12")
    t, K = cov(w, L)
    low = t + r * (
        F(".07") + F(22 * phase(K / r, m + 3) + 42 * phase(K / r, m + 4), 64)
    )
    base = (
        s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496)
        - F("104.64")
        + F(".013")
        + schur.opening(s)
    )
    if u:
        base += u * images(2 * s / u, 7)
    total = 0
    for args, k0, k1 in [(A, 0, 24), (C, 24, 110)]:
        O, Z, D, f = [F(x, 100) for x in args]
        assert 0 < f < 1
        costs = high_terms(L, v, h, f, O, Z, D)
        a0 = high_table(v, h, f, O, Z, D, k0, k1)
        total += ex((a0 + sum(costs)) / (v * 32)) ** 32
    y = base + low + v * (logup(total) + F(".05"))
    if verbose:
        print(
            "terms",
            float(L),
            m,
            *[round(float(x), 5) for x in (base, low, y)],
            flush=True,
        )
    return y


def strategy(L):
    if L <= F("1.2"):
        return [
            (44, 56, 20, (100, 100, 100, 10), (150, 95, 140, 60)),
            (36, 56, 18, (115, 100, 140, 12), (175, 105, 205, 56)),
        ]
    return [
        (44, 56, 20, (100, 80, 120, 18), (130, 100, 195, 46)),
        (38, 56, 16, (100, 100, 100, 14), (135, 105, 215, 46)),
    ]


if __name__ == "__main__":
    for k in (50, 80, 90, 95, 100, 105, 110, 115, 120, 130, 140, 150):
        L = F(k, 100)
        vals = [branch(L, 1, *job, True) for job in strategy(L)]
        cap = {
            50: 830,
            80: 1029,
            90: 1114,
            95: 1160,
            100: 1209,
            105: 1261,
            110: 1316,
            115: 1375,
            120: 1439,
            130: 1587,
            140: 1748,
            150: 1956,
        }
        assert sum(vals) / 2 <= F(cap[k], 100)
        assert vals[0] < (F("13.2") if k <= 120 else F("17.63"))
        assert (
            s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496)
            - F("104.64")
            + schur.opening(s)
            > 1
        )
        print("combined", k, float(sum(vals) / 2), flush=True)
    assert 2 * ex((F("17.63") - 1 - 116) / 64) ** 64 < 2**-142
    assert 2 * ex((F("13.2") - 1 - 114) / 64) ** 64 < 2**-142
    assert max(F(11400, 92), F(11600, 94)) < F(".693") * 179
    assert F(8, 2 ** (208 - 179)) < F("0.00000002")

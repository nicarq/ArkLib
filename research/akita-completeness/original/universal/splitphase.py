from functools import cache
from itertools import product
from math import ceil, comb

from sixphase import F, N, S, ex, logup
from skewphase import pick, root, weights

assert __debug__
M = 10**13
W = 10**144
binomials = [comb(N, i) for i in range(N + 1)]
totals = (95, 110, 135)


def up(x):
    return ceil(M * x)


def divide(x, y):
    return (x + y - 1) // y


@cache
def moment(k):
    return F(weights()[k], S * binomials[k])


@cache
def factors(k):
    a, e, b = pick(k)
    m = k // 2
    one = up(root(moment(k), k))
    if m:
        lo = up(root(moment(m), m))
        hi = up(root(moment(k) / moment(m), k - m))
        w = ceil(W * moment(m) * F(M, hi) ** m)
    else:
        lo = one
        hi = 0
        w = 0
    return up(a * a), up(e * e), up(b * b), one, lo, hi, w


@cache
def data():
    return [factors(k) for k in range(1, N + 1)]


@cache
def decision():
    return [tuple(v / M for v in row[:6]) + (row[-1] / W,) for row in data()[:115]]


@cache
def tangent(h, s):
    if not s:
        return 0, 0
    assert s <= 1
    y = sum(
        comb(9, k) * comb(k, k // 2) * h ** (9 - k) * (s / 2) ** k
        for k in (0, 2, 4, 6, 8)
    )
    b = (h + s) ** 9 - y
    r = F(ceil(float(y + F(".18") * b) ** (1 / 9) * 10**10), 10**10)
    a = (8 * r**9 + y) / (9 * r**8) - h
    assert a >= 0 and b >= 0
    return up(a), up(b / (9 * r**8))


@cache
def layout(c, drop):
    rows = []
    flags = []
    for g in range(c, 64, 3):
        r = (64 * (9 - c) + g) // 3
        bad = r in (151, 152) or (184 <= r < 195 and r != 191)
        m = (
            2
            + int(c != 0)
            + int(g >= 4)
            + int(g < 12 or g >= 36)
            + int(c == 1 and g < 26)
        )
        if 14 <= g < 22:
            rows.extend([(m + 1, False, bad)] * 15 + [(m, True, bad)])
        elif 24 <= g < 26:
            rows.extend([(m + 1, False, bad)] * 8 + [(m, True, bad)] * 8)
        else:
            rows.extend([(m, False, bad)] * 16)
        if bad:
            flags.append(g)
    assert flags == ([0, 3, 6], [40, 43, 46, 49, 52, 55, 58], [5, 8])[c]
    if c == 0:
        for _ in range(16):
            rows.remove((4, False, drop))
    assert len(rows) == N
    return rows


@cache
def terms(a, e, b, t, u, v, row, live):
    m, last, bad = row
    scale = F("1.60") ** ((1 - 2 * live) * bad)
    single = t * a**m * (min(1, F("1.053") * a) if last else 1)
    return tuple(F(up(q * scale), M) for q in (single, u * e**m, v * b**m))


def group(c, drop, live, lo, t, u, v):
    hi = min(N, lo + 7)
    a, e, b = map(max, zip(*(pick(k) for k in range(lo, hi + 1)), strict=True))
    rows = layout(c, drop)
    s = h = d = r = F(0)
    singles = []
    for row in rows:
        x, y, z = terms(a, e, b, t, u, v, row, live)
        if live and row[-1]:
            r += x + y + z
            singles.append(F(0))
        else:
            if live:
                assert F("1.9") * (x + y + z) < 1
            s += x
            h += y
            d += z
            singles.append(x)
    return hi, (s + h + d + r) / N, sorted(singles), h / N, d / N, r / N


def choices(y, singles, h, d, r, low, high, live):
    for v in range(42, 191, 8):
        z = F(v, 100)
        if z * singles[-1] > 1:
            continue
        mask = up(y + z * r)
        e, b = up(z * h), up(z * d)
        xs = [z * s for s in singles]
        a = sum(up(s) for s in xs)
        t = 0
        rate = z ** (-high if z < 1 else -low)
        opts = []
        for k in range(22):
            j = divide(a, N)
            coefficient = divide(t, N)
            if live:
                opts.append((mask, j, e, b, coefficient))
            else:
                opts.append((mask + j + e + b, 0, 0, 0, coefficient))
            if k < 21:
                for value in xs[16 * k : 16 * (k + 1)]:
                    left, right = tangent(y, value)
                    a += left - up(value)
                    t += right
        yield rate, opts


def probe(x, live):
    h, j, e, b, t = [v / M for v in x]
    if not live:
        return h**N * sum(w / S * (t / h) ** k for k, w in enumerate(weights()[:100]))
    total = 1.0
    for k, (v, u, w, one, lo, hi, ratio) in enumerate(decision(), 1):
        a = (j * v + e * u + b * w) / h
        d = t * v / h
        total += binomials[k] * min(
            (a + d * one) ** k, (a + d * lo) ** k + ratio * (a + d * hi) ** k
        )
    return h**N * total


@cache
def denom(k):
    return M**k


def exact(x, live):
    h, j, e, b, t = x
    if not live:
        acc = 0
        for i, w in enumerate(reversed(weights())):
            acc = acc * t + w * h**i
        return F(acc, S * denom(N))
    total = W
    for k, (v, u, w, one, lo, hi, ratio) in enumerate(data(), 1):
        a = j * v + e * u + b * w
        d = t * v

        def arg(c, a=a, d=d):
            return divide(a * M + d * c, h * M)

        value = min(W * arg(one) ** k, W * arg(lo) ** k + ratio * arg(hi) ** k)
        total += divide(binomials[k] * value, denom(k))
    return F(total * h**N, W * denom(N))


def profile(T, c, live, drop):
    t = F(T, N)
    y = F(
        up(
            1
            + F(".013") * t * t / 2
            + F(".001") * t**4 / 24
            + ex(t)
            - sum((1, t, t * t / 2, t**3 / 6, t**4 / 24))
        ),
        M,
    )
    u = F(".987") * t * t / 2
    v = t**3 / 6 + F(".999") * t**4 / 24
    t *= F(".73") ** (1 - 2 * live)
    u *= F(".66") ** (1 - 2 * live)
    v *= F(".66") ** (1 - 2 * live)
    ans = [ceil(W * y**N)] * 22
    for low in range(1, N + 1, 8):
        high, base, singles, h, d, r = group(c, drop, live, low, t, u, v)
        base = F(up(base), M)
        plain = sum(binomials[k] * base**k * y ** (N - k) for k in range(low, high + 1))
        plain = ceil(W * plain)
        if plain < W // 10000:
            ans = [a + plain for a in ans]
            continue
        options = list(choices(y, singles, h, d, r, low, high, live))
        saved = {}
        for j in range(22):
            rate, items = min(
                options,
                key=lambda pair, j=j, live=live: (
                    float(pair[0]) * probe(pair[1][j], live)
                ),
            )
            key = (rate, items[j])
            if key not in saved:
                saved[key] = ceil(W * rate * exact(items[j], live))
            ans[j] += min(plain, saved[key])
    return [logup(F(a, W)) for a in ans]


def table(T, c):
    a = profile(T, c, 0, False)
    b = profile(T, c, 1, False)
    if c == 0:
        b = list(map(max, b, profile(T, c, 1, True)))
    return [ceil(500 * (x + y)) for x, y in zip(a, b, strict=True)]


tables = {
    95: [
        [
            25227,
            25227,
            25002,
            24677,
            24065,
            23450,
            22839,
            22234,
            21633,
            21038,
            20447,
            19859,
            19273,
            18689,
            18101,
            17421,
            16740,
            16060,
            15329,
            14552,
            13659,
            12773,
        ],
        [
            17192,
            17192,
            17180,
            17048,
            16860,
            16673,
            16480,
            16235,
            15834,
            15431,
            15030,
            14631,
            14156,
            13682,
            13170,
            12621,
            12078,
            11525,
            10969,
            10355,
            9733,
            9111,
        ],
        [
            17728,
            17728,
            17633,
            17181,
            16722,
            16267,
            15816,
            15360,
            14911,
            14462,
            14018,
            13580,
            13145,
            12713,
            12208,
            11708,
            11150,
            10587,
            10019,
            9453,
            8838,
            8219,
        ],
    ],
    110: [
        [
            30101,
            30086,
            29836,
            29435,
            28728,
            28017,
            27301,
            26585,
            25873,
            25169,
            24472,
            23784,
            23097,
            22418,
            21741,
            20979,
            20226,
            19476,
            18667,
            17808,
            16841,
            15873,
        ],
        [
            20299,
            20299,
            20236,
            20104,
            19918,
            19706,
            19485,
            19203,
            18751,
            18300,
            17846,
            17395,
            16852,
            16308,
            15722,
            15097,
            14475,
            13860,
            13247,
            12578,
            11906,
            11232,
        ],
        [
            20939,
            20938,
            20804,
            20330,
            19815,
            19293,
            18778,
            18267,
            17754,
            17242,
            16731,
            16222,
            15719,
            15217,
            14636,
            14057,
            13429,
            12806,
            12188,
            11575,
            10918,
            10252,
        ],
    ],
    135: [
        [
            39217,
            39203,
            38864,
            38384,
            37542,
            36694,
            35845,
            34999,
            34155,
            33309,
            32465,
            31624,
            30781,
            29938,
            29086,
            28142,
            27202,
            26251,
            25252,
            24211,
            23067,
            21954,
        ],
        [
            25909,
            25909,
            25831,
            25571,
            25293,
            25022,
            24741,
            24391,
            23822,
            23262,
            22713,
            22174,
            21547,
            20920,
            20253,
            19538,
            18824,
            18118,
            17405,
            16633,
            15869,
            15100,
        ],
        [
            26884,
            26884,
            26658,
            26005,
            25354,
            24707,
            24062,
            23426,
            22803,
            22187,
            21578,
            20975,
            20380,
            19789,
            19107,
            18427,
            17699,
            16960,
            16226,
            15498,
            14737,
            13980,
        ],
    ],
}


def classes(products):
    a = [0, 0, 0]
    for j in range(64):
        if products[(j + 4) // 8]:
            a[j % 3] += 1
    return max(0, a[0] - 1), a[1], a[2]


@cache
def row(b):
    out = {}
    for bits in product([0, 1], repeat=9):
        r = sum(bits[:-1])
        hi = sum(x for j, x in enumerate(bits[:-1]) if 15 <= 4 + (b - 16) * 8 + j < 60)
        out.setdefault((bits[0], bits[-1], r, hi), set()).add(classes(bits))
    return out


def estimate(table, first):
    state = {(x, 0, 0): 0 for x in (0, 1)}
    for b in range(first, 23):
        wt = {
            key: max(
                22 * table[0][x] + 21 * (table[1][y] + table[2][z]) for x, y, z in vals
            )
            for key, vals in row(b).items()
        }
        new = {}
        for (f, n, h), price in state.items():
            for (g, t, r, d), v in wt.items():
                if f == g:
                    new[t, n + r, h + d] = max(new.get((t, n + r, h + d), 0), price + v)
        state = new
    return [
        F(
            max(
                price
                for (t, r, d), price in state.items()
                if r + t >= n - (65 - (23 - first) * 8 - 1) and d >= 24
            ),
            64000 * (23 - first),
        )
        for n in range(24, 66)
    ]


@cache
def prices(T):
    a = estimate(tables[T], 16)
    b = estimate(tables[T], 17)
    return tuple(min(x, y) for x, y in zip(a, b, strict=True))


def price(T, n):
    assert 24 <= n <= 65
    return prices(T)[n - 24]


if __name__ == "__main__":
    assert F(".993612") ** 8 * F("1.053") >= 1
    for T in totals:
        for c in range(3):
            checked = table(T, c)
            assert len(checked) == 22
            assert all(x <= y for x, y in zip(checked, tables[T][c], strict=True))
            assert tables[T][c] == sorted(tables[T][c], reverse=True)
            print(T, c, checked[0], checked[-1], flush=True)
        print(T, float(price(T, 24)), float(price(T, 65)), flush=True)

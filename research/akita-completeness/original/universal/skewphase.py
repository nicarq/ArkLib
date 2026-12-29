from functools import cache
from itertools import product
from math import ceil, comb, log

from activity import F
from renyiphase import G, kernels, root
from sixphase import D as SCALE
from sixphase import N, S, counts, envelope, ex, logup, tilts, weights

assert __debug__
D = 10**24


def up(x):
    return ceil(D * x)


def inc():
    n = 2**98
    total = [0] * 32
    for k in range(31, 0, -1):
        m = max(j for j in range(k, 129) if comb(j, k) <= n)
        for a in range(k + 1):
            total[a] += comb(m - a, k - a)
        n -= comb(m, k)
        if not n:
            break
    assert n == 0 and total[0] == 2**98
    return total


w = inc()


@cache
def odd(j):
    y = F(up(G**j), D)
    a = up(1 / y - 1)
    b = up((y**-4 + 1) / 2 - 2 / y + 1)
    c = up((y**4 + y**-4) / 2 - 1)
    assert min(a, b, c) >= 0
    r = [D]
    for _ in range(31):
        r.append((r[-1] * c + D - 1) // D)
    R = [comb(96, i) * z for i, z in enumerate(r)]
    V = [D] + [0] * 31
    H = 0
    for i in range(32):
        if i:
            V = [
                (x * a + z * b + D - 1) // D
                for x, z in zip(V, [0] + V[:-1], strict=True)
            ]
        m = V
        for _ in range(32 - i):
            m = [x + (v * a + D - 1) // D for x, v in zip(m, [0] + m[:-1], strict=True)]
        H += comb(32, i) * sum(
            R[k] * w[i + k] * sum(m[t] * w[k + t] for t in range(32 - k))
            for k in range(32 - i)
        )
    return root(min(1, F(H, D**2 * 2**196) * y**124), 2 * j)


@cache
def polys():
    vals = {1: {}, 2: {}}
    X = range(-2, 3)
    p = [(2, 1), (1, 4), (0, 4), (1, 4), (2, 1)]
    p = [(p[j + 2],) if j != 0 else (p[j + 2], (2, 2)) for j in X]

    for ij in product(X, repeat=4):
        k = sum((ij[q] - ij[q - 1]) ** 2 for q in range(4))
        for sel in product(*(p[i + 2] for i in ij)):
            d = sum(i for i, t in sel)
            v = 1
            for _, t in sel:
                v *= t
            for s in (1, 2):
                table = vals[s]
                table[s * k, d] = table.get((s * k, d), 0) + v
    return vals


@cache
def two(j):
    y = F(up(G**j), D)
    tabs = []
    for table in polys().values():
        A = [0] * 9
        for (k, d), v in table.items():
            A[d] += up(y**k * v / 256)
        tabs.append(A)

    def score(k):
        z = k / 100
        return sum(
            m * log(sum(x * z**i for i, x in enumerate(A)))
            for m, A in zip([8, 24], tabs, strict=True)
        ) - 62 * log(z)

    z = F(min(range(30, 121, 3), key=score), 100)
    a, b = [sum(F(x, D) * z**i for i, x in enumerate(A)) for A in tabs]
    return root(min(1, a**8 * b**24 / (2**196 * z**62)), 2 * j)


@cache
def pick(j):
    a, b = kernels(j)
    r = min(a, odd(j))
    p = min(b, max(two(j), odd(2 * j) ** 2))
    return r, p, b


def profile(T, c):
    m = counts(c)
    assert all(i % 16 == 0 for i in m)
    n = 3 + int(c != 0)
    t = F(ceil(T * SCALE), SCALE * N)
    q = F(".013")
    cc = F(".001")
    y = (
        1
        + q * t * t / 2
        + cc * t**4 / 24
        + ex(t)
        - 1
        - t
        - t * t / 2
        - t**3 / 6
        - t**4 / 24
    )
    u = (1 - q) * t * t / 2 + t**3 / 6 + (1 - cc) * t**4 / 24
    y, u = [F(ceil(SCALE * x), SCALE) for x in (y, u)]
    u2 = (1 - q) * t * t / 2
    u3 = u - u2
    W = weights()
    wa = [x / S for x in W]
    vals = [y**N] * 22
    for jj in range(1, N, 6):
        j = jj + 5
        a, e2, b = map(max, zip(*(pick(k) for k in range(jj, j + 1)), strict=True))
        base = (
            sum(
                k * (t * a ** (n + i) + u2 * e2 ** (n + i) + u3 * b ** (n + i))
                for i, k in enumerate(m, 1)
            )
            / N
        )
        base = F(ceil(SCALE * base), SCALE)
        plain = sum(comb(N, k) * base**k * y ** (N - k) for k in range(jj, j + 1))
        if plain <= F(1, 1000):
            vals = [x + plain for x in vals]
            continue
        options = []
        for z0 in tilts:
            z = F(z0, 10)
            U = [y + z * (u2 * e2 ** (n + i) + u3 * b ** (n + i)) for i in (1, 2, 3)]
            V = [z * t * a ** (n + i) for i in (1, 2, 3)]
            if max(V) > 1:
                continue
            ratios = [s / h for s, h in zip(V, U, strict=True)]
            assert ratios == sorted(ratios, reverse=True)
            R = [
                (envelope(h, s), ceil(SCALE * (h + s)))
                for h, s in zip(U, V, strict=True)
            ]
            blocks = [p for p, r in zip(R, m, strict=True) for _ in range(r // 16)]
            assert len(blocks) == 21
            x = sum(p for _, p in blocks)
            h = 0
            forw = []
            for k in range(22):
                L = (x + 20) // 21
                M = (h + 20) // 21
                approx = (
                    (L / SCALE) ** N
                    * sum(w * (M / L) ** i for i, w in enumerate(wa[:120]))
                    / float(z) ** (j if z < 1 else jj)
                )
                forw.append((approx, L, M, z))
                if k < 21:
                    (g, lin), p = blocks[-1 - k]
                    x += g - p
                    h += lin
            options.append(forw)
        for k in range(22):
            _, L, M, z = min(row[k] for row in options)
            acc = 0
            for i, w in enumerate(reversed(W)):
                acc = acc * M + w * L**i
            value = F(acc, SCALE**N * S) / z ** (j if z < 1 else jj)
            vals[k] += min(value, plain)
    return [logup(x) for x in vals]


tables = {
    110: [
        [
            29590,
            29590,
            29189,
            28397,
            27599,
            26770,
            25957,
            25164,
            24375,
            23588,
            22815,
            22058,
            21111,
            20168,
            19215,
            18277,
            17360,
            16458,
            15577,
            14724,
            13896,
            13047,
        ],
        [
            17928,
            17928,
            17861,
            17574,
            17116,
            16587,
            16066,
            15540,
            15008,
            14481,
            13954,
            13438,
            12918,
            12382,
            11856,
            11338,
            10810,
            10283,
            9765,
            9089,
            8423,
            7769,
        ],
        [
            20623,
            20623,
            20460,
            19900,
            19362,
            18799,
            18234,
            17685,
            17154,
            16627,
            16108,
            15606,
            15078,
            14384,
            13701,
            13024,
            12348,
            11651,
            10970,
            10288,
            9595,
            8916,
        ],
    ],
    135: [
        [
            38690,
            38690,
            38139,
            37121,
            36105,
            35103,
            34110,
            33131,
            32166,
            31202,
            30226,
            29253,
            28055,
            26877,
            25721,
            24580,
            23463,
            22367,
            21262,
            20177,
            19124,
            18101,
        ],
        [
            22998,
            22998,
            22911,
            22465,
            21751,
            21083,
            20410,
            19738,
            19070,
            18421,
            17782,
            17167,
            16574,
            15984,
            15417,
            14844,
            14239,
            13644,
            13057,
            12286,
            11509,
            10724,
        ],
        [
            26674,
            26674,
            26370,
            25636,
            24894,
            24161,
            23440,
            22731,
            22028,
            21330,
            20653,
            19985,
            19325,
            18488,
            17667,
            16873,
            16102,
            15355,
            14626,
            13866,
            13088,
            12323,
        ],
    ],
    95: [
        [
            24721,
            24721,
            24422,
            23759,
            23070,
            22389,
            21707,
            21026,
            20357,
            19693,
            19039,
            18388,
            17553,
            16735,
            15938,
            15165,
            14359,
            13549,
            12754,
            11975,
            11211,
            10422,
        ],
        [
            15171,
            15171,
            15118,
            14955,
            14544,
            14071,
            13610,
            13136,
            12655,
            12177,
            11708,
            11230,
            10755,
            10285,
            9823,
            9365,
            8913,
            8471,
            8033,
            7418,
            6809,
            6194,
        ],
        [
            17385,
            17385,
            17245,
            16840,
            16416,
            15949,
            15464,
            14989,
            14522,
            14050,
            13588,
            13127,
            12647,
            12019,
            11400,
            10775,
            10147,
            9532,
            8930,
            8336,
            7750,
            7138,
        ],
    ],
    155: [
        [
            47038,
            47038,
            46374,
            45233,
            44084,
            42932,
            41789,
            40659,
            39537,
            38416,
            37311,
            36219,
            34888,
            33562,
            32249,
            30954,
            29681,
            28436,
            27224,
            26068,
            25015,
            24112,
        ],
        [
            27675,
            27675,
            27581,
            26932,
            26082,
            25240,
            24409,
            23595,
            22803,
            22023,
            21251,
            20508,
            19778,
            19059,
            18357,
            17676,
            17019,
            16382,
            15763,
            14973,
            14204,
            13353,
        ],
        [
            32269,
            32269,
            31873,
            30965,
            30073,
            29198,
            28341,
            27496,
            26652,
            25796,
            24957,
            24129,
            23315,
            22313,
            21345,
            20414,
            19508,
            18587,
            17689,
            16823,
            15982,
            15171,
        ],
    ],
}


@cache
def price(T, n):
    assert 20 <= n <= 65
    m = tables[T]
    plain = F(22 * m[0][0] + 21 * (m[1][0] + m[2][0]), 64000)
    if n == 20:
        return plain
    h = 65 - n
    b = min(h, 6)
    values = range(200, 2251, 20)
    coeff = [
        [max(x - d * (21 - j) for j, x in enumerate(row)) for d in values] for row in m
    ]
    total = min(
        22 * (7 * coeff[0][j] + (3 * h + b) * u)
        + 21 * (7 * (coeff[1][k] + coeff[2][k]) + (5 * h - b) * v)
        for j, u in enumerate(values)
        for k, v in enumerate(values)
        if 22 * u >= 21 * v
    )
    return min(plain, F(total, 7 * 64000))


if __name__ == "__main__":
    assert max(tables) == 155
    for T, rows in tables.items():
        assert len(rows) == 3
        for c, row in enumerate(rows):
            assert len(row) == 22 and row == sorted(row, reverse=True)
            vals = profile(F(T), c)
            assert all(ceil(1000 * x) <= y for x, y in zip(vals, row, strict=True))
            print(T, c, ceil(1000 * vals[0]), ceil(1000 * vals[-1]), flush=True)

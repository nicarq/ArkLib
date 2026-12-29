from decimal import Decimal as D
from functools import cache
from math import ceil

from ncall import B, bins
from nswap import groups
from nswap import layout as geometry
from nweighted import L, ln, logd


def w(k):
    t = (3 * k + 2) % 512
    return 16 if t < 80 else 6 if t < 240 else 3


W = sum(map(w, range(512)))
assert W == 4 * (4 * 80 + 160 * 3 // 2 + 272 * 3 // 4)
co = [sum(w(t) for t in range(512) if geometry(t) == k) for k in groups]
starts = (0,) + B[:-1]


@cache
def charge(t):
    v = D(t) / 1000
    z = D(0)
    for g in range(0, 512, 32):
        a = list(map(w, range(g, g + 32)))
        z += D(sum(a)) * sum(logd(v * k / sum(a)) for k in a) / W
    return z


@cache
def marks(j):
    if j >= 107:
        return 64 * W
    return min(
        64 * W,
        ceil(
            W
            * min(
                (j * L + charge(t) + D(".001") + D(2) ** (j - 110) * 2) * 1000 / t
                for t in range(10, 4001, 10)
            )
        ),
    )


def run(data, cutoff, threshold=0, counts=co):
    print("radius", cutoff, flush=True)
    data = {n: v for n, v in data.items() if n >= cutoff}

    def upper(i, j, q):
        if threshold:
            return min(
                [10**8]
                + [
                    -((-(a[i][j] * 10**8) >> (160 - q)) // (threshold**2 - n**2))
                    for n, a in data.items()
                    if n < threshold
                ]
            )
        return min(
            [1008000000]
            + [
                n * n - cutoff**2 + ((a[i][j] + 2 ** (160 - q) - 1) >> (160 - q))
                for n, a in data.items()
            ]
        )

    costs = {}
    qmax = 149
    for q in range(1, qmax + 1):
        v = [[upper(i, j, q) for j in range(len(B))] for i in range(len(counts))]
        intercept = [
            sum(
                r * max(y - a * b for y, a in zip(row, starts))
                for r, row in zip(counts, v)
            )
            for b in range(0, 5000001, 25000)
        ]
        costs[q] = [
            min(x + 25000 * j * marks(m) for j, x in enumerate(intercept))
            for m in range(1, 108)
        ]
    return costs


from collections import Counter

from nweighted import exp


def radius_mass(data, threshold):
    q = 2**32 - 99
    z = D(0)
    for i, k in enumerate(groups):
        row = [
            min(
                [D(1)]
                + [
                    D(a[i][j]) / (2**160 * (threshold**2 - n**2))
                    for n, a in data.items()
                    if n < threshold
                ]
            )
            for j in range(len(B))
        ]

        def line(h, d, row=row):
            return max(z * (h + d - t) / h for z, t in zip(row, starts))

        z += groups[k] * min(
            max(
                line(h, 16),
                sum(line(h, j * j) for j in range(-8, 8)) * 2**32 / (16 * q)
                + 12 * line(h, 64) / q**4,
            )
            for h in range(1, 53)
        )
    return min(1, z)


def dist(costs, R, M, limit):
    bins = Counter()
    cap = (M * M - R * R) * W
    for m in range(1, 108):
        for q in range(1, 150):
            bits = m + q - int(m == 107)
            bins[min(costs[q][m - 1], cap)] += 1 << (256 - bits)
    bins[cap] += 1 << 107
    assert sum(bins.values()) == 1 << 256
    out = Counter()
    remain = ceil(D(limit) * 2**256)
    for t, w in sorted(bins.items(), reverse=True):
        if not remain:
            break
        out[-(-t // (4 * 10**8))] += min(w, remain)
        remain -= min(w, remain)
    return out


@cache
def coeff(t, s):
    return exp(L * t * s / 10000)


def price(z, s):
    x = sum(v * coeff(t, s) for t, v in z.items()) / 2**256
    u = ln(x)
    return ceil(u * 100 / (L if u < 0 else D(".6931471805599453"))) / 100


def schedule(data, R):
    costs = run(data, R)
    slopes = (0, 300, 400, 500, 600, 700, 800, 900, 1000, 1200)
    print("powers", *slopes, flush=True)
    for a, b in zip(
        (11500, *range(12000, 26000, 1000)), (*range(12000, 26000, 1000), 26000)
    ):
        if b <= R:
            continue
        p = radius_mass(data, a)
        z = dist(costs, R, b, p)
        print(a, b, *[price(z, s) for s in slopes], flush=True)


if __name__ == "__main__":
    rows = dict(bins())
    for x in (11500, 12000):
        schedule(rows, x)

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


def run(data, cutoff, threshold=0):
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
        v = [[upper(i, j, q) for j in range(len(B))] for i in range(len(groups))]
        intercept = [
            sum(
                r * max(y - a * b for y, a in zip(row, starts)) for r, row in zip(co, v)
            )
            for b in range(0, 5000001, 25000)
        ]
        costs[q] = [
            min(x + 25000 * j * marks(m) for j, x in enumerate(intercept))
            for m in range(1, 108)
        ]
    if not threshold:
        from ncmoment import costs_power

        costs_power(costs)
    for s in (
        (32, 64, 100, 150, 200, 250, 300, 350, 400, 450, 500, 550, 600)
        if threshold
        else (
            1,
            2,
            4,
            6,
            8,
            10,
            12,
            15,
            17,
            20,
            25,
            30,
            35,
            40,
            45,
            50,
            55,
            60,
            70,
            80,
            100,
            120,
            140,
            160,
            180,
            200,
            220,
            240,
            260,
            280,
            300,
            320,
            340,
            360,
            380,
            400,
            420,
            440,
            460,
        )
    ):
        y = 0
        for m in range(1, 108):
            q = max(
                [0]
                + [
                    q
                    for q in costs
                    if costs[q][m - 1] <= s * 4 * (10**8 if threshold else 10**9)
                ]
            )
            y += 2 ** (qmax - q + (1 if m == 107 else 0) - m + 108)
        z = D("1.10") * (D(y) / 2 ** (qmax + 108)) + D(1) / 2**145
        print(threshold, s, -ceil(100 * ln(z) / L) / 100, flush=True)


if __name__ == "__main__":
    data = dict(bins())
    for cutoff in (11500, 12000, 13000, 14000):
        run(data, cutoff)

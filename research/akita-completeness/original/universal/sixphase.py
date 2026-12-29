import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / f) for f in ("l3", "terminal")
)
from functools import cache
from itertools import pairwise
from math import ceil, comb, log

from earlier import abs_hat
from rawlinear import F, ex, logup
from renyiphase import G, cov, kernels, p
from variablephase import counts, single

assert __debug__
N = 336
D = 10**15
S = 10**155
C = F(".22")
profiles = [
    [
        32679,
        32679,
        32679,
        32151,
        31187,
        30242,
        29316,
        28415,
        27531,
        26668,
        25801,
        24928,
        23843,
        22771,
        21719,
        20687,
        19674,
        18676,
        17669,
        16663,
        15677,
        14695,
    ],
    [
        19411,
        19411,
        19411,
        19411,
        18856,
        18209,
        17576,
        16955,
        16323,
        15690,
        15070,
        14459,
        13863,
        13271,
        12677,
        12077,
        11489,
        10910,
        10343,
        9569,
        8816,
        8086,
    ],
    [
        22536,
        22536,
        22536,
        22270,
        21590,
        20918,
        20261,
        19619,
        18981,
        18344,
        17719,
        17095,
        16478,
        15678,
        14871,
        14082,
        13310,
        12542,
        11787,
        11013,
        10252,
        9509,
    ],
]
tilts = (3, 5, 7, 9, 10, 11, 13, 15, 17, 19, 22, 26, 30, 40)


def laplace():
    for k in range(1, 13):
        for j in range(1, 10):
            assert abs_hat([1] * 16, k * j) <= G ** (k * k)
    vals = [S]
    for j in range(1, N + 1):
        y = F(ceil(D * G**j), D)

        def nh(d, y=y):
            c = [
                sum(comb(i, k) * y ** (d * (i - 2 * k) ** 2) for k in range(i + 1))
                / 2**i
                / y ** (2 * i)
                for i in range(7)
            ]
            ans = 0
            for i in range(7):
                ans += max(0, c[0]) * comb(6, i) * p**i
                c = [v - u for u, v in pairwise(c)]
            return ans

        q = y**372 * nh(1) ** 32 * nh(2) ** 96

        def term(d, y=y):
            return [
                sum(comb(i, k) * y ** (d * (i - 2 * k) ** 2) for k in range(i + 1))
                * comb(6, i)
                for i in range(7)
            ]

        a, b = term(1), term(2)

        def trial(i, a=a, b=b):
            z = i / 200
            return (
                32 * log(sum(float(t) * z**k for k, t in enumerate(a)))
                + 96 * log(sum(float(t) * z**k for k, t in enumerate(b)))
                - 186 * log(z)
            )

        z = F(min(range(31, 145, 4), key=trial), 200)
        r = (
            sum(t * z**k for k, t in enumerate(a)) ** 32
            * sum(t * z**k for k, t in enumerate(b)) ** 96
            / (2**774 * z**186)
        )
        vals.append(min(vals[-1], ceil(S * min(q, r))))
    return vals


@cache
def weights():
    return tuple(comb(N, j) * x for j, x in enumerate(laplace()))


@cache
def kernel(j):
    return tuple(F(ceil(D * x), D) for x in kernels(j))


@cache
def envelope(h, s):
    U = sum(
        comb(9, k) * h ** (9 - k) * s**k * comb(k, k // 2) / 2**k
        for k in (0, 2, 4, 6, 8)
    )
    V = (h + s) ** 9 - U
    assert V >= 0
    u = F(ceil(10**9 * float(U + C * V) ** (1 / 9)), 10**9)
    return ceil(D * (8 * u**9 + U) / (9 * u**8)), ceil(D * V / (9 * u**8))


def profile(T, c):
    m = counts(c)
    assert all(i % 16 == 0 for i in m)
    n = 3 + int(c != 0)
    t = F(ceil(T * D), D * N)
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
    y, u = [F(ceil(D * x), D) for x in (y, u)]
    W = weights()
    wa = [x / S for x in W]
    vals = [y**N] * 22
    for jj in range(1, N, 6):
        j = jj + 5
        a, b = map(max, zip(*(kernel(k) for k in range(jj, j + 1))))
        base = (
            sum(k * (t * a ** (n + i) + u * b ** (n + i)) for i, k in enumerate(m, 1))
            / N
        )
        base = F(ceil(D * base), D)
        plain = sum(comb(N, k) * base**k * y ** (N - k) for k in range(jj, j + 1))
        if plain <= F(1, 1000):
            vals = [x + plain for x in vals]
            continue
        options = []
        for z0 in tilts:
            z = F(z0, 10)
            U = [y + z * u * b ** (n + i) for i in (1, 2, 3)]
            V = [z * t * a ** (n + i) for i in (1, 2, 3)]
            if max(V) > 1:
                continue
            ratios = [s / h for s, h in zip(V, U)]
            assert ratios == sorted(ratios, reverse=True)
            R = [(envelope(h, s), ceil(D * (h + s))) for h, s in zip(U, V)]
            blocks = [p for p, r in zip(R, m) for _ in range(r // 16)]
            assert len(blocks) == 21
            x = sum(p for _, p in blocks)
            h = 0
            forw = []
            for k in range(22):
                L = (x + 20) // 21
                M = (h + 20) // 21
                approx = (
                    (L / D) ** N
                    * sum(w * (M / L) ** i for i, w in enumerate(wa[:120]))
                    / float(z) ** (j if z < 1 else jj)
                )
                forw.append((approx, L, M, z))
                if k < 21:
                    (g, l), p = blocks[-1 - k]
                    x += g - p
                    h += l
            options.append(forw)
        for k in range(22):
            _, L, M, z = min(row[k] for row in options)
            acc = 0
            for i, w in enumerate(reversed(W)):
                acc = acc * M + w * L**i
            value = F(acc, D**N * S) / z ** (j if z < 1 else jj)
            vals[k] += min(value, plain)
    return [min(single(T, c), logup(x)) for x in vals]


if __name__ == "__main__":
    T = cov(F(".40"), F("1.50"))[1] / F(".20")
    for c in range(3):
        result = profile(T, c)
        assert len(result) == len(profiles[c]) == 22 and profiles[c] == sorted(
            profiles[c], reverse=True
        )
        assert all(ceil(1000 * x) <= y for x, y in zip(result, profiles[c]))
        print(c, [ceil(1000 * x) for x in result], flush=True)

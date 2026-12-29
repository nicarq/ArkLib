from fractions import Fraction as Q
from functools import cache
from itertools import pairwise
from math import log

from earlytrace import bounds, eta, ex, grid, hconst, initial, logup, mask
from extprice import A, images, low, opening
from suffixcap import bound, quartet

assert __debug__
s = Q(96 * 217, 4 * 10**9)
assert 2 * 109 * 128 * 22500 + 2 * 128 * 77000 + bound() <= 1100000000
assert 76735993 + 264 * 14336 + 384 * 224 <= 81000000
assert 5 * 687165 <= 3440000
assert 224 * 4096 * 128 == 117440512
assert 224 * 4096 * 64 <= 58730000
assert 117440512 + 3520 * 14336 <= 167910000
assert Q(3520 * 224, 32) == 24640
t = Q(135, 10**6)
r = 1 - 4760 * t
assert eta**256 * ex(-t * 16 * (77000 - 3584 / r) / 16) ** 16 / r**16 < Q(1, 2**170)
assert min((15808 + 128 * t) // 1024 for t in range(5, 109)) == 16
assert max((15808 + 128 * t + 127) // 1024 for t in range(5, 109)) == 29
assert Q(1, 2**140) + Q(1, 2**144) + Q(1, 2**154) + Q(1, 2**160) + Q(
    64 * 8, 2**170
) + Q(1, 2**243) + Q(1, 2**675) < Q(1, 2**139)

prices = {
    2: [
        "6.518",
        "7.253",
        "8.027",
        "8.845",
        "9.708",
        "10.621",
        "11.586",
        "12.608",
        "13.688",
    ],
    4: [
        "6.382",
        "7.074",
        "7.800",
        "8.561",
        "9.362",
        "10.203",
        "11.091",
        "13.235",
        "19.318",
    ],
    6: [
        "5.693",
        "6.318",
        "6.974",
        "7.664",
        "8.391",
        "9.156",
        "9.964",
        "11.569",
        "16.904",
    ],
    -4: [
        "4.469",
        "4.988",
        "5.538",
        "6.120",
        "6.738",
        "7.395",
        "8.091",
        "8.832",
        "9.620",
    ],
    -6: [
        "3.311",
        "3.710",
        "4.134",
        "4.585",
        "5.067",
        "5.580",
        "6.127",
        "6.710",
        "7.334",
    ],
}


def table(m):
    return (
        [(Q(0), Q(0))]
        + [(Q(6000 + i * 500, 10**9), Q(v)) for i, v in enumerate(prices[m])]
        if m
        else A
    )


def trial(e, w, h):
    def f(b):
        t = 0.525 * float(s) / b
        u = t * 1.1e9 / h
        if u >= 1:
            return 1e20
        v = t * 112 * e / ((w + h) * (1 - u))
        if v >= 1:
            return 1e20
        return (
            224 * 1024 * hconst(b)
            - 58.8 * (81e6 * log(1 - u) / u + e * log(1 - v) / v / (1 - u))
        ) / b

    return min(range(42000, 100001, 500), key=f)


def phi(u):
    assert 0 < u < 1
    return logup(1 / (1 - u)) / u


@cache
def H(e, w, h):
    b = trial(float(e), float(w), float(h))
    t = Q(21, 40) * s / b
    u = t * 1100000000 / h
    v = t * 112 * e / ((w + h) * (1 - u))
    return (
        s
        * (
            224 * 1024 * hconst(b)
            + Q(294, 5) * (81000000 * phi(u) + e * phi(v) / (1 - u))
        )
        / b
    )


@cache
def combined(E, l, r, w, h):
    x = Q(0)
    for k in range(l + 1, r + 1):
        d = Q(0) if k == 1 else Q(1694, 1000) - k
        x += ex((H(E[k - 1], w, h) / h + d) / 4) ** 4
    return h * (logup(max(1, x * ex(40))) - 40)


def price(E, jobs, idx):
    full = Q(0)
    end = 0
    for l, r, W, J, m in jobs:
        assert end == l
        end = r
        w, h = Q(W, 100), Q(J, 100)
        z = 1 - w - h
        assert z > 0
        fixed = s * (1024 * 9632 + 4816 * (1888 + 240) + 224 * 192 + 56 * 512) - Q(
            96 * 109, 100
        )
        n = (
            Q(1, 100)
            + fixed
            + w * low(s / w, table(m))
            + z * images(s / z)
            + opening(s)
        )
        v = combined(E, l, r, w, h)
        full += ex(n + v)
        print("part", idx, m, l, r, W, J, float(n), float(v), float(n + v), flush=True)
    assert end == 100
    return logup(full)


def run():
    mask()
    initial()
    g = grid()
    E = tuple(bounds(g, k)[0] * 10**6 for k in range(1, 101))
    assert all(a <= b for a, b in pairwise(E))
    assert E[-1] >= 230080000
    jobs = [(2, ((0, 100, 55, 36, 2),), 1249)]
    for m, K in [(2, 1212), (4, 1187), (6, 1124), (-4, 1015), (-6, 904), (0, 1575)]:
        jobs.append(
            (
                m,
                (
                    (0, 20, 62, 28, m),
                    (
                        20,
                        100,
                        53 if m else 58,
                        42 if m else 38,
                        m if m < 0 or m == 2 else 2 if m else 0,
                    ),
                ),
                K,
            )
        )
    for i, (m, plan, k) in enumerate(jobs):
        z = price(E, plan, i)
        print("total", i, m, float(z), k, flush=True)
        assert z <= Q(k, 100)


if __name__ == "__main__":
    quartet()
    run()

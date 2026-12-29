from bisect import bisect_right

from m5 import (
    F,
    certify,
    charge,
    distribution,
    freq,
    logup,
    p,
    pricing,
    row,
    setup,
    sh,
    upper,
)
from weighted import RATE, V
from weighted import logup as ln_up

assert __debug__


def plan(a, b, N):
    def y(n, r, t=b):
        return charge(sh.price(n, r, a, t, N))

    c, d = y(5, 0), y(5, 224)
    fee = max(64 * (y(5, 0, b // 2) / 2 - c), 16 * (y(5, 224, b // 2) / 2 - d), 0)
    fixed = 240 * c + 72 * d + fee
    l, z = [pricing(n, a, b, N) for n in (4, 5)]
    law = distribution([1, 2, 2, 2] * 2)
    g = 512 // b
    t, u, w = F(33, 50), F(33, 200), F(7, 40)
    assert t + u + w == 1
    five = (
        72 * t * logup(sum(x * upper(z(16 * j) / t) for j, x in enumerate(law)) / 16**8)
    )
    four = t * row(l, 12 / t) + u * row(l, 3 / u) + w * row(z, 1 / w)
    price = F(39, 40) * g * a - fixed - four - five
    print(
        "price", a, N, float(fixed), float(five), float(four), float(price), flush=True
    )
    return price


vs = [
    800,
    1000,
    1200,
    1400,
    1600,
    1800,
    2000,
    2250,
    2500,
    3000,
    3500,
    4000,
    5000,
    6000,
    7000,
    8000,
    9000,
    10000,
]
ns = [
    7000,
    7500,
    8000,
    8500,
    9000,
    9500,
    10000,
    10500,
    11000,
    11500,
    12000,
    12500,
    13000,
    13500,
    14000,
]


def sched(N, v):
    return F(
        max(
            4,
            (
                18
                - (N - 6500) // 700
                - (
                    0
                    if v < 1100
                    else 1
                    if v < 2100
                    else 3
                    if v < 3700
                    else 5
                    if v < 6100
                    else 7
                )
            ),
        ),
        4,
    )


def grid():
    data = {n: [] for n in ns}
    for v in vs:
        setup(v)
        for n in ns:
            m = int(plan(sched(n, v), 8, n))
            assert m > 0
            data[n].append(m)
        print("progress", v, data, flush=True)
    print("final", data, flush=True)
    return data


exp = 400


def env(values, r):
    xs = [0] + [1000 * v for v in vs]
    ys = [1 << (exp - int(m * r)) for m in values + [values[-1]]]
    for j in range(2, len(xs)):
        ys[j] = max(
            ys[j],
            ys[j - 1]
            + p.up(
                (ys[j - 1] - ys[j - 2]) * (xs[j] - xs[j - 1]), xs[j - 1] - xs[j - 2]
            ),
        )
    assert ys == sorted(ys)

    def price(x):
        i = min(bisect_right(xs, x), len(xs) - 1)
        return ys[i - 1] + p.up(
            (ys[i] - ys[i - 1]) * (x - xs[i - 1]), xs[i] - xs[i - 1]
        )

    return price


def cases():
    t = freq.prepare()
    tab = {}
    for s in range(311):
        for c in range(min(224, (620 - s) // 2) + 1):
            v = 346000 + p.up(49760 * freq.bound(s, c), freq.D)
            z = freq.cap(t, s, c) + freq.T
            tab[v] = min(tab.get(v, z), z)
    frontier = []
    for v, z in sorted(tab.items(), reverse=True):
        if not frontier or z < frontier[-1][1]:
            frontier.append((v, z))
    print("prices", len(frontier), flush=True)
    return frontier


def gradeUpper(values, r, fr):
    price = env(values, r)
    h = max(p.up(2 * freq.T * price(v), z) for v, z in fr)
    return (exp - (h - 1).bit_length()) / r


def grade(data):
    fr = cases()
    assert all(
        v <= 9500000 or 2 * freq.T * (v - 9500000) * 2**152 <= 500000 * z for v, z in fr
    )
    table = {}
    for n, y in data.items():
        table[n] = {k: int(gradeUpper(y, F(k, k - 1), fr)) for k in (3, 4, 5, 6)}
        table[n][0] = int(gradeUpper(y, F(1), fr))
    print("costs", table, flush=True)
    return table


def gain(n, t, r, k):
    T = t * 10**6 + 125440 * k
    R = r * 10**6 + 2 * 125440 * k
    d = n * n / V
    assert d > T
    return (d - T - R * ln_up(1 + (d - T) / R)) / (2 * RATE)


def verify_gram(data):
    assert len(vs) <= 27
    assert 5 * 2 * 56 * 224 == 125440
    assert 2 * 10 * 64 * 56 == 71680
    table = grade(data)
    assert table[7000][0] >= 149
    for t in [40, 50, 60, 70, 80, 90, 100]:
        out = []
        for r in (t, F(t, 4)):
            vals = []
            for i, n in enumerate(ns):
                choices = {1: 0} if i + 1 == len(ns) else table[ns[i + 1]]
                vals.append(
                    max(
                        gain(n, t, r, k) / (156 - v) - 71680 * k
                        for k, v in choices.items()
                        if k
                    )
                )
            out.append(int(min(vals) / 10000))
        print("upper T, permissible L in 10000", t, *out, flush=True)
    for i, n in enumerate(ns[:-1]):
        k = 4 if n in (7000, 8000) else 3
        for t, a, b in zip(
            range(40, 101, 10),
            [238, 214, 184, 153, 125, 100, 78],
            [299, 281, 263, 246, 226, 195, 166],
            strict=True,
        ):
            for r, l in [(t, a), (F(t, 4), b)]:
                assert (
                    gain(n, t, r, k) / (10000 * l + 71680 * k) + table[ns[i + 1]][k]
                    >= 155
                )
                assert gain(ns[-1], t, r, 1) / (10000 * l + 71680) >= 155
    s = F(101, 100)

    def b(n):
        return F(1, 2**n)

    total = (
        b(182)
        + s**7
        * (
            64 * b(151)
            + b(148)
            + b(160)
            + 512 * b(160)
            + 80 * b(160)
            + 512 * b(162)
            + b(152)
            + F(105, 100) * (b(149) + b(157) + 3 * 512 * len(ns) * b(155))
        )
        + F(39, 40) ** 4096
    )
    print("units 2^-140", float(total * 2**140))
    assert total < b(140)


if __name__ == "__main__":
    certify()
    verify_gram(grid())

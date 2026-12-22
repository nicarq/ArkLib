import json
import subprocess
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, log
from pathlib import Path

from phasegrid import bins, rows, upper_shape
from quarter import C, R, exp_minus, up

assert __debug__


def coefficients(t):
    v = [max(0, 2 * (((x + 8) // 16 + 8) % 16 - 8) ** 2 - t) for x in range(256)]
    assert sum(a * (-1) ** x for x, a in enumerate(v)) == 0
    f = [up(sum(v) * R, 256)]
    for k in range(1, 128):
        a = sum(u * C[(k * j) & 255] for j, u in enumerate(v))
        if k == 1:
            f.append(up(a + sum(v), 128))
        elif k <= 4 and a + sum(v) < 0:
            f.append(0)
        else:
            f.append(up(abs(a) + sum(v), 128))
    return f


@cache
def verify():
    n = 2**98
    for (j, a, b, q, d), l, u in rows():
        h = j + a + b + q
        assert Q(max(-l, u), n) <= Q(617, 1000) ** min(h, 126 - h)
    assert exp_minus(383 * 126, 2000)[1] * 30 <= R * Q(2, 10**9)
    assert all(exp_minus(77 * k * k, 246000)[1] <= C[k] - 1 for k in range(1, 17))
    s = n
    a = [0] * 128
    fixed = []
    for k in range(31, 0, -1):
        if not s:
            break
        m = max(r for r in range(k, 129) if comb(r, k) <= s)
        s -= comb(m, k)
        for i in range(m):
            a[i] += comb(m - 1, k - 1)
        for i in fixed:
            a[i] += comb(m, k)
        fixed.append(m)
    assert max(a) * 1000 <= 246 * n and not s
    return [Q(x, n) for x in a]


@cache
def orientation():
    p = verify()
    n = 2**98
    assert exp_minus(383 * 124, 2000)[1] * 30 <= R * Q(2, 10**9)
    assert all(exp_minus(761 * k * k, 2460000)[1] <= C[k] - 1 for k in range(1, 17))
    z = [Q() for _ in range(66)]
    for h in range(66):
        s = [
            (k, l, u)
            for k, l, u in rows()
            if sum(k) in (h, h - 1) and sum(k[:-1]) <= 63
        ]
        a, b = [max([Q()] + [Q(-l, n) for k, l, u in s if k[-1] == d]) for d in [0, 1]]
        z[h] = a + h * b / 112
        assert z[h] <= Q(105199, 10**8)
        if h <= 3:
            assert z[h] == 0
        if h >= 4:
            assert all(2 * max(-l, u) <= n for _, l, u in s)
        assert all(Q(l, n) >= -Q(19633, 10**6) + Q(2, 10**9) for _, l, u in s)
    assert max(z) + Q(2, 10**9) <= Q(1052, 10**6)
    for (j, a, b, q, d), l, u in rows():
        h = j + a + b + q
        x = min(h, 126 - h)
        y = d if h <= 63 else 1 - d
        assert Q(max(-l, u), n) <= Q(617, 1000) ** x * Q(763, 1000) ** y
    return p


@cache
def EXP(x):
    return Q(exp_minus(x.numerator, x.denominator)[0], R), Q(
        exp_minus(x.numerator, x.denominator)[1], R
    )


@cache
def logs(n):
    if n == 0:
        return Q()
    a = int(-log(C[n] / R) * 1e12)
    while exp_minus(a, 10**12)[1] > C[n] - 1:
        a += 1
    return Q(a, 10**12)


@cache
def credit(a, b):
    v = Q(max(0, abs(C[a] - C[b]) - 2), C[a] + C[b] + 2)
    return v * v / 2


def pair(c, profile):
    p = verify()
    A, B, Cw, D, E = [1000 - x for x in profile]
    w = [Q(x, A) for x in [A] * 121 + [B, Cw, D, D, D, E, 0]]
    P = [
        sum(
            Q(2 * comb(n - 2, k - 1), 2**98)
            for n, k in [(126, 31), (122, 30), (121, 29)]
            if max(120, i) < n
        )
        for i in range(128)
    ]
    z = []
    for a in range(17):
        for b in range(a % 2, 17 - a, 2):
            if a + b == 0:
                continue
            y = (max(p) * (logs(a) + logs(b)) - P[0] * credit(a, b)) / (a * a + b * b)
            z.append((y, a, b))
    assert max(z)[0] <= c
    err = [Q() for i in range(128)]

    def h(s, a, b):
        return max(
            Q(),
            p[s] * logs(a)
            + max(p) * logs(b)
            - P[s] * credit(a, b)
            - c * (w[s] * a * a + b * b),
        )

    def solo(s, a):
        return max(Q(), p[s] * logs(a) - c * w[s] * a * a)

    peaks = []
    for a in range(1, 9):
        assert solo(0, a) == 0
        q = []
        for s in range(121, 128):
            v = solo(s, a)
            q.append(v)
            err[s] = max(err[s], v)
        for j in range(4):
            peaks.append(
                (
                    sum(v * (2 - int((i + j) % 4 == 0)) for i, v in enumerate(q, 121))
                    / sum(
                        (2 - int((i + j) % 4 == 0)) * u * a * a for i, u in enumerate(w)
                    ),
                    a,
                    -1,
                    j,
                )
            )
    for a in range(17):
        for b in range(a % 2, 17 - a, 2):
            if a + b == 0:
                continue
            q = []
            for s in range(121, 128):
                v = h(s, a, b)
                u = h(s, b, a)
                q.append(v + u)
                err[s] = max(err[s], u, v)
            for j in range(4):
                peaks.append(
                    (
                        sum(
                            v * (2 - int((i + j) % 4 == 0))
                            for i, v in enumerate(q, 121)
                        )
                        / sum(
                            (2 - int((i + j) % 4 == 0)) * u * (a * a + b * b)
                            for i, u in enumerate(w)
                        ),
                        a,
                        b,
                        j,
                    )
                )
    p0 = max(peaks)
    print(
        "regular",
        ceil(max(z)[0] * 10**12),
        "excess",
        ceil(30 * sum(err) / c),
        "ratio",
        ceil(p0[0] * 10**12 / c),
        "worst packet",
        p0[1:],
    )
    return 30 * sum(err) / c, p0[0] / c


def sign(v):
    return 1 if v >= 0 else -1


def coeff_signed(t):
    v = [max(0, 2 * (((x + 8) // 16 + 8) % 16 - 8) ** 2 - t) for x in range(256)]
    return [sum(u * C[(k * j) & 255] for j, u in enumerate(v)) for k in range(128)]


rates = (509, 535, 535, 620, 800)
active = (18, 36, 54, 92, 110)
incompatible = (55, 37, 73, 19, 91, 109)
W, w1, w2, w3 = 491, 465, 380, 200
weights = [W] * 121 + [w1, w1, w2, w2, w2, w3, 0]
first = 10000
step = 125
split = 2
knots = (0, 4, 8, 12, 16)
scale = 224 * 10**6
a = Q(749, 10**7)
drift = Q(10, 10**6)


def ceiling(h):
    assert h >= 0
    alpha = upper_shape(rates)
    return up((10**6 - alpha) * exp_minus(h, R)[1] + alpha * R, 10**6) + up(
        2 * R, 10**9
    )


def levels(t):
    f = coefficients(t)
    sf = coeff_signed(t)
    total = 256 * f[0] // R + 1
    assert sf[18] < -total and f[1] < 0
    g = f[:]
    f[0] += up(ceiling(split * R) * f[18], R)
    f[18] = 0
    extra = 0
    for k in incompatible:
        assert abs(C[(7 * k) % 256]) > 1 and abs(sf[k]) > total
        expected = sign(C[(7 * k) % 256])
        if expected == sign(sf[k]):
            continue
        h, v = max(
            (
                min(
                    (
                        R
                        - C[(x * k) % 256] * (-1 if expected > 0 else -s)
                        - 1
                        + u * (R - s * C[18 * x % 256] - 1)
                    )
                    * sum(weights)
                    // 2000
                    for x in range(17)
                    for s in [1, -1]
                )
                - u * split * R,
                u,
            )
            for u in range(65)
        )
        cap = max(1052 * R // 1000000, ceiling(h))
        extra += up(cap * g[k], R)
        g[k] = 0
        if t == 0:
            print("conflict", k, v, h, cap)
    return f, g, extra


def run():
    p = orientation()
    assert (W, w1, w1, w2, w3) == tuple(1000 - x for x in rates) and Q(w3, W) <= Q(
        118, 245
    )
    deficit = ceil(Q(7680 * (128 * W - sum(weights)), W))
    original = ceil(
        7680 * sum(max(Q(), u * 1000 / 246 - Q(v, W)) for u, v in zip(p, weights))
    )
    D, gamma = pair(a, rates)
    print("alpha", upper_shape(rates), "fall", deficit, "small T correction", original)
    policies = {t: levels(t) for t in knots}
    with open("scalar.in", "w") as f:
        print(
            W,
            w1,
            w2,
            w3,
            upper_shape(rates),
            step,
            first,
            exp_minus(100, 10**6)[1],
            file=f,
        )
        print(*C, file=f)
        print(*(int(i in active) for i in range(128)), file=f)
        for t, (x, y, extra) in policies.items():
            print(2 * t, *x, file=f)
            print(2 * t + 1, *y, file=f)
    with open("scalar.in") as f, open("scalar.out", "w") as g:
        subprocess.run(["./scalar"], stdin=f, stdout=g, check=True)
    rows = [
        list(map(int, line.split()))
        for line in Path("scalar.out").read_text().splitlines()
    ]
    assert [(x, y) for x, y, *_ in rows] == [
        (2 * t + i, j)
        for t in knots
        for i in range(2)
        for j in range(first, 120001, step)
    ]
    grid = sorted({(x, y) for x, y, *_ in bins(2)})
    result = [[u, v, []] for u, v in grid]
    for t, (x, y, extra) in policies.items():
        prices = []
        B = Q(-x[1], R)
        small = (
            2 * (Q(246 * (first + original), 1000) + Q(2427, 8)) / 256
            + drift * gamma * first
            + Q(extra, R)
        )
        prices.append((0, first, ceil(scale * small), []))
        for j, l, z, *arg in rows:
            if j // 2 != t:
                continue
            h = l + step if l < 120000 else 430080
            lo, hi = EXP(h * a)
            r = (
                Q(z + extra, R)
                + drift * gamma * h
                - B * lo
                + D * max(Q(), B * a * hi - drift)
            )
            prices.append((l, h, ceil(scale * r), [j, *arg]))
        best = max(prices, key=lambda v: v[2])
        print("knot", t, best, "millionths", up(best[2], 224))
        if t == 0:
            assert best[2] <= scale * Q(439, 10)
        for u, v, z in result:
            z.append(
                max(cost for l, h, cost, _ in prices if l <= v and h >= u - deficit)
            )
    Path("scalar.json").write_text(json.dumps(result))


if __name__ == "__main__":
    run()

import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))
from fractions import Fraction as F
from functools import cache
from math import ceil

from certificate import P, cos_range, exp_up, power_up
from earlier import abs_hat
from generaltrace import early, high, s, schur
from halfpair import energy, images

assert __debug__
A = F(".014163")
M = F(".000104")
G = F(".993612")
frac = A / (224 * M)
p = F(9, 100)


def weights():
    g = [F(0)] * 128
    coeff = F("3.5") * F(5, 8) * (4 * F(5, 8) + F("1.05") + 4 + F(".53") * 272 / 512)
    coeff /= (6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2) * 10**6
    m = [1] * 16 + [2] * 48 + [1] * 16
    err = 0
    for i in range(128):
        lo = sum(x * cos_range(4 * (i - j))[0] for j, x in enumerate(m))
        hi = sum(x * cos_range(4 * (i - j))[1] for j, x in enumerate(m))
        weight = -coeff * lo / (2 * P)
        err = max(err, coeff * (hi - lo) / (2 * P))
        a = 4 * (i % 16)
        j = i // 16 % 4
        if not j:
            g[a + i // 64 * 64] += weight
        elif i < 64:
            g[a + j] += weight
            g[a + 68 - j] += weight
        else:
            g[a + 64 + j] += weight
            g[a + 4 - j] -= weight
    v = [abs(x) + 2 * err for x in g]
    assert sum(v) <= A and all(x <= M * (1 + (i % 4 != 0)) for i, x in enumerate(v))


def score(k, b):
    return k * k - F(43, 2) + b * (k + F(1, 2))


def lower(t, b):
    total = F(0)
    for d, n in [(1, 32), (2, 96)]:

        def cost(y, d=d):
            return (
                sum(
                    (sum(early.ex(t * d * score(k, y)) for k in range(i - 8, 8, 2)) / 8)
                    ** 4
                    for i in (0, 1)
                )
                / 2
            )

        total += F(n, 4) * early.logup(max(1, cost(b), cost(-b)))
    return total


@cache
def amplitude(t, b):
    v = [224 * t * score(k, b) for k in range(-8, 8)]
    a = [exp_up(x) for x in v]
    err = F(sum(y - P * P // exp_up(-x) for y, x in zip(a, v)), 16)
    return [F(sum(a), 16 * P)] + [(abs_hat(a, 16 * h) + err) / P for h in range(1, 16)]


@cache
def wave(x, n, phase):
    y = [F(0)] * 16
    for j in range(1, 256):
        h = min(j % 128, 128 - j % 128)
        if j % 16 and (h == 1) == phase:
            cost = (
                F(power_up(ceil(P * G), (2 * x - n) * h * h), P)
                if h < 8
                else F(power_up(64 * P // 100, x), P)
            )
            y[j % 16] += cost * abs_hat([1] * 16, j)
    return y


@cache
def middle(t, b, x, phase):
    def price(y, n):
        v = amplitude(t, y)
        return (F(0) if phase else v[0] - 1) + sum(
            i * j for i, j in zip(v, wave(x, n, phase))
        )

    b0, b1 = [price(0, n) for n in (0, x)]
    c0, c1 = [max(price(b, n), price(-b, n), price(0, n)) for n in (0, x)]
    assert F(1, 4) <= frac <= F(3, 4)
    return max(
        (F(3, 4) - frac + u) * b0 + (F(1, 4) - u) * b1 + (frac - u) * c0 + u * c1
        for u in (0, F(1, 4))
    )


def direct(w, L):
    t = s / w
    v = L * M / s
    c = 1024 * w * p * lower(t / p, v)
    for n, x in ((384, 155), (640, 186)):
        c += n * w * (1 - p) * sum(middle(t / (1 - p), v, x, z) for z in (True, False))
    return c


def phase_terms(w, L):
    t = s / w
    v = L * M / s
    c = 1024 * w * p * lower(t / p, v)
    return (
        c + 1024 * w * (1 - p) * middle(t / (1 - p), v, 155, False),
        1024 * w * (1 - p) * middle(t / (1 - p), v, 155, True),
    )


D = 10**36


def up(x):
    return ceil(D * x)


def mul(x, y):
    return (x * y + D - 1) // D


def power(x, n):
    acc = D
    while n:
        if n % 2:
            acc = mul(acc, x)
        n //= 2
        x = mul(x, x)
    return acc


@cache
def mass(n):
    z = [D]
    a = F(".257")
    for _ in range(31 * n):
        y = [0] * (len(z) + 2)
        for j, x in enumerate(z):
            y[j] += mul(x, up(F(3, 4)))
            y[j + 1] += mul(x, up(a / 4))
            y[j + 2] += mul(x, up((1 - a) / 4))
        z = y
    return z


def phaseprice(K, n, N=336, m=208):
    t = F(ceil(10**6 * K), 10**6 * N)
    a = F(".9747")
    rest = early.ex(t) - 1 - t - t**2 / 2 - t**3 / 6
    v = [F(power(up(a), j), D) for j in range(62 * (n + 1) + 1)]
    z = [up(1 + t * y + t * t * (1 + y**4) / 4 + t**3 * y / 6 + rest) for y in v]
    extra = [power(x, m) for x in z]
    b = 0
    for j, x in enumerate(mass(n)):
        y = sum(mul(p, extra[i + j]) for i, p in enumerate(mass(1)))
        b += mul(x, mul(power(z[j], N - m), y))
    return early.logup(max(1, F(b, D)))


def checkphase():
    assert (1 + F(".246") / 3) ** 32 <= (1 + F(".257") / 3) ** 31
    for j in range(1, 4):
        for l in (1, 2):
            assert abs_hat([1] * 16, 2 * j * l) <= F(".9747") ** (
                l * l * (4 if j == 2 else 1)
            )
    assert F("1.05") * F("1.01") * F("1.000000005") * early.ex(-F(".07")) < 1
    for i in range(3):
        rows = [r for r in range(12) if (r + i) % 3 == 0 and r != 6]
        J = [k for k in range(1024) if k // 16 % 3 == i]
        assert len(rows) == (3 if i == 0 else 4)
        assert len(J) >= 336 and sum(k < 192 or k >= 576 for k in J) >= 208
        for k in J:
            for r in rows:
                c, j = divmod(64 * r + k // 16, 3)
                assert j == 0 and not 129 <= c < 141
    assert 3 * 336 <= 1024
    assert early.eta ** (45 * 2048) * F("1.01") * early.ex(-F(".013")) < 1


@cache
def highlog(delta, w, h, r):
    v = w + h - r
    x = 0
    for k, e in enumerate(energy(delta), 1):
        d = 0 if k == 1 else F("1.694") - k
        x += early.ex((high(e, w - r, h, 1252000000) / v + d) / 4) ** 4
    return v * early.logup(max(1, x))


def pair(L, X, Y, R, delta, second):
    w, h, r = F(X, 100), F(Y, 100), F(R, 100)
    u = 1 - w - h
    assert 0 <= r <= w and (u > 0 if second else u == 0)
    fixed = s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496) - F("104.64")
    if r:
        b, c = phase_terms(w, L)
        ph3 = phaseprice(c / r, 3)
        ph4 = phaseprice(c / r, 4)
        low = b + r * (F(".07") + F(22 * ph3 + 42 * ph4, 64))
    else:
        low = direct(w, L)
    return (
        fixed
        + F(".013")
        + schur.opening(s)
        + low
        + highlog(delta, w, h, r)
        + (u * images(2 * s / u, 7) if u else 0)
    )


if __name__ == "__main__":
    weights()
    checkphase()
    for (i, delta, base, double), limit in zip(
        (
            (0, 0, (52, 48, 24), (40, 48, 16)),
            (20, 0, (60, 40, 24), (48, 40, 16)),
            (40, 0, (60, 40, 28), (52, 40, 20)),
            (0, 15, (52, 48, 0), (44, 38, 0)),
            (18, 15, (62, 38, 0), (52, 32, 0)),
        ),
        (848, 999, 1282, 1138, 1322),
        strict=True,
    ):
        x = pair(F(i, 100), *base, delta, False)
        y = pair(F(i, 100), *double, delta, True)
        assert (x + y) / 2 <= F(limit, 100)
        print(i, delta, float(x), float(y), float((x + y) / 2), flush=True)

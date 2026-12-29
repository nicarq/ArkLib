from fractions import Fraction as F
from functools import cache
from math import ceil, comb

import basis
from earlier import BUDGET, abs_hat
from early import charge, order, rec
from first import major
from propagate import ONE, even_cdf, kernel, sqrt_up, up
from shift import RATE
from weighted import PARAMS, u

assert __debug__
STEP = 50
NORM = 5000
POWER = 16
MU = 5084
VAR = 833000
END = 14336


def check_moments():
    f = [2 * (((j + 8) // 16 + 8) % 16 - 8) ** 2 - 43 for j in range(256)]
    a = [abs_hat(f, i) / 2 for i in range(256)]
    b = [abs_hat([x * x for x in f], i) / 4 for i in range(256)]
    assert sum(f) == 0 and a[128] == 0 and b[0] == F(1513, 4)
    assert sum(a) < 112 and sum(b) < 8460 and b[1] + b[129] < 125
    assert a[1] + a[129] < F("13.214") and a[2] + a[130] < F("3.41")
    assert a[3] + a[131] < 2 and a[129] + a[130] < F(1, 4)
    assert MU == BUDGET[11][3] - 4816
    assert VAR >= BUDGET[11][4] - 416 * b[0]
    assert VAR < MU * (END - MU)


def higher(norm):
    R = F(85, 4) * 2 * 11 * 224 * 2 * 31
    L = 85 * NORM
    assert norm > 0

    def cap(j):
        t = RATE * j
        y = norm**2 + R + sqrt_up(ceil(4 * L * t * (R + 2 * norm**2))) + 2 * L * t
        return min(ceil((y + 448 * ell) / a) for a, ell in lines)

    lines = [
        (a, max([0] + [a * i * i - (256 * i - 136) ** 2 for i in range(1, 9)]))
        for a in range(38000, 60001, 1000)
    ]
    hist = {}
    for j in range(1, 164):
        k = up(cap(j), STEP)
        hist[k] = hist.get(k, 0) + (1 << (163 - j))
    hist[k] += 1
    assert k == max(hist) and sum(hist.values()) == 2**163
    return hist


def endpoint():
    assert F(512, 510) * F(8, 7) * (F(1, POWER) + F(1, 2) + F(1, 4)) <= 1
    loss = F(4 * comb(10, 2), order**2)
    for i in range(-1, 10):
        for z in range(1 if i == -1 else 2):
            start, n = 448, 64
            if i in [6, 7] and z == 0:
                start = 256
            if i == 8 and z == 0:
                start, n = 96, 32
            if i == 9 and z == 1:
                start = 960
            assert start % n == 0
            live = [j for j in range(start, start + n) if i == -1 or (j >> i) & 1 == z]
            assert len(live) in (32, 64) and all(
                (3 * j + d) % 512 >= 240 for j in live for d in range(3)
            )
            assert len({j % 512 for j in live}) == len(live)
            score = (
                (order - 1)
                * F(order - 1, order - 2) ** 10
                * rec((1,) * len(live), 1, 16)
            )
            loss += score / (order if i != -1 else 1)
    assert loss < u(184)
    assert basis.rr ** (128 * 11) * (1 + u(24)) ** (32 * 11) < F(1001, 1000)


@cache
def lows():
    m = up(END, STEP)
    A = [0] * (m + 1)
    for i, w in enumerate(even_cdf()):
        A[up(4 * i, STEP)] += w
    v = [0] * (2 * m + 1)
    for i, s in enumerate(A):
        for j, t in enumerate(A):
            v[i + j] += s * t
    assert sum(v) == 1 << 768
    return v


def root(z, n):
    while n > 1:
        assert n % 2 == 0
        z = sqrt_up(z * ONE)
        n //= 2
    return z


def profile(a, N, n, b, last):
    assert POWER == 16 and b in [8, 16]
    h = higher(N)
    source = kernel(n, a * b)
    total = last + 4 * up(END, STEP) + 5
    assert total + max(h) <= len(source)
    values = [up(x ** (POWER // b), ONE ** (POWER // b - 1)) for x in source]
    at = [
        root(up(sum(w * values[j + k] for k, w in h.items()), 1 << 163), POWER // 2)
        for j in range(1, total)
    ]
    assert at == sorted(at)
    V = []
    y = at[0]
    slope = 2 * up(at[1] - y, 2)
    bend = 0
    for i in range(len(at) - 2):
        assert slope >= 0 and y >= at[i] and y + slope >= at[i + 1]
        bend = max(bend, up(at[i + 2] - 2 * at[i + 1] + at[i], 2))
        V.append(y + slope // 2)
        y += slope
        slope += 2 * bend
    d = END - MU
    target = [
        (up(2 * (MU * d - VAR), d * STEP), d**4),
        (up((END + MU) * d - VAR, d * STEP), 2 * VAR * d * d),
        (up(2 * END, STEP), VAR**2),
    ]
    mass = (d * d + VAR) ** 2
    assert sum(y for k, y in target) == mass
    q = lows()
    L = [
        up(sum(V[i + k] * w for k, w in target), mass) ** 2
        for i in range(len(q) + last)
    ]
    return [
        charge(
            up(
                sum(x * y for x, y in zip(q, L[i : i + len(q)], strict=True)),
                ONE << 768,
            )
        )
        / 4
        for i in range(last + 1)
    ]


def calc(N, a):
    price5 = profile(a, N, 5, 8, 288)
    price4 = profile(a, N, 4, 8, 293)
    donor = profile(a, N, 5, 16, 5)[5]
    base = 88 * donor + 32 * price5[5] + 240 * price5[0]
    l, z = major(price4[5:]), major(price5)
    t = F(57, 100)
    four = t * basis.row(l, 4 / t) + (1 - t) * basis.row(l, 5 / (1 - t))
    q = basis.distribution([1, 2, 2, 2] * 2)
    five = (
        80
        * t
        * basis.logup(
            sum(v * basis.upper(z(16 * i) / t) for i, v in enumerate(q)) / sum(q)
        )
    )
    price = F(39, 40) * 512 * a - base - four - five
    print(N, a, *[float(v) for v in [base, four, five, price]], flush=True)
    return price


def tau(n):
    return F(12 if n <= 13000 else 11 if n <= 14500 else 10 if n <= 16000 else 9, 25)


def error_sum():
    a = F(101, 100)
    b = F(105, 100)
    error = (
        u(147)
        + u(160)
        + u(969)
        + a * b * u(149)
        + a**6
        * (
            u(155)
            + u(160)
            + 512 * u(163)
            + b * (len(PARAMS) + 1) * u(151)
            + u(148)
            + 512 * u(160)
            + 176 * u(160)
        )
        + F(39, 40) ** 4096
    )
    assert error < u(145)
    print("total in units of 2^-145", float(error * 2**145))


if __name__ == "__main__":
    check_moments()
    endpoint()
    for n, _, e in PARAMS:
        assert calc(n, tau(n)) >= e + 10
    error_sum()

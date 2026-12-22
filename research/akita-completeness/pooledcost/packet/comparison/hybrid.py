import json
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path

from check import HI, R, low, lower, middle
from obstruction import BANDS, SPREAD, centered, grid

assert __debug__
C = 14336
K = 12
N = 7
Y = 14000
X = 9798
L = SPREAD // (Y - 4816)
P = F(SPREAD + L * (L + 1), (Y - 4816 + L) * (Y - 4815 + L))


def binomial(n, p):
    d = p.denominator
    x = p.numerator
    vals = [comb(n, j) * x**j * (d - x) ** (n - j) for j in range(n + 1)]
    assert sum(vals) == d**n
    return vals


def lines(n, k, p, y, lo):
    m = 2 * (512 - n * k)
    col = binomial(n, p)
    ref = binomial(m, F(4816, C))
    den = sum(col) * sum(ref)
    cum = [0] * (m + 2)
    first = [0] * (m + 2)
    for i in range(m, -1, -1):
        cum[i] = cum[i + 1] + ref[i]
        first[i] = first[i + 1] + C * i * ref[i]
    count = 0
    worst = F(0)
    for row in json.loads(Path(R / "billing/events.json").read_text()):
        a, b = map(F, row[4:6])
        v = F(0)
        for j, z in enumerate(col):
            delta = 2 * k * (j * y + (n - j) * lo) - a
            t = min(m + 1, max(0, int(-delta // C) + 1))
            v += z * (delta * cum[t] + first[t])
        v /= den
        assert 0 <= v <= b
        count += 1
        worst = max(worst, v / b)
    assert count == 20
    print(
        "low event upper checks",
        count,
        "worst ratio in millionths",
        ceil(worst * 10**6),
    )


def layout():
    i = 103
    t0 = {(33 * i + 3 * q) % 64 for q in range(11)}
    assert {(16768 + 11 * i + q) // 256 for q in range(11)} == {69}
    t1 = {(28 + 8 * 5 + q) % 64 for q in range(8)}
    marks = (
        t0 | t1 | {(r + 1) % 64 for r in t0} | {22, 24, 36, 39, 37, 40, 10, 11, 52, 55}
    )
    allowed = [
        j
        for j in range(512)
        if BANDS[j] != 1 and not {171 * j % 512 // 16, 171 * j % 512 // 16 + 32} & marks
    ]
    assert len(allowed) == 86
    assert K * N <= len(allowed) and len(set(allowed[: K * N])) == K * N
    print(
        "excluded groups",
        len(marks),
        "eligible five-image positions",
        len(allowed),
        "used",
        K * N,
    )


def hybrid(ex2, full):
    layout()
    d = Y - 4816
    a = L + 1 - (d + L + 1) * P
    b = (d + L) * P - L
    low(full, {Y: P, 4816 - L: a, 4815 - L: b})
    middle(full, X, P, [100000, 105000, 706, 708])
    events = []
    for j in range(1, 5):
        freq = comb(N, j) * P**j * (1 - P) ** (N - j)
        terms = [
            (K * j, 5, HI, Y, False),
            (K * (N - j), 5, X, 4815 - L, False),
            (352 - K * N, 5, X, 4816, True),
            (160, 4, X, 4816, True),
        ]
        events.append((freq, terms))
    return lower(ex2, events)


def maxima(full):
    for u in (28097, 28193):
        assert 2 * Y < u
        tail = F(sum(full[u - C :]), sum(full))
        assert 512 * tail**2 < 1 / F(10**12)
    print("two old low maxima, first and hybrid laws below 1e-12")


if __name__ == "__main__":
    full = grid(False)
    ex2 = centered(full, grid(True))
    lines(0, 0, F(0), 0, 0)
    lines(64, 8, F(1159, 668712), 14336, 4800)
    lines(N, K, P, Y, 4816 - L)
    maxima(full)
    z = hybrid(ex2, full)
    assert z > F(100309, 10**9)
    print("hybrid comparison only", int(z * 10**9))

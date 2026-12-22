import json
from fractions import Fraction as F
from functools import cache
from math import comb, isqrt
from pathlib import Path

from classes import profile
from obstruction import BANDS, BETA, GAMMA, LEVELS, SPREAD, G, M, S, centered, grid

assert __debug__
R = Path.cwd().parent
D = 10**6
EXACT = F(600, 1000)
HI = 28672
TYPES = ((5, 352), (4, 160))
assert BANDS.count(1) == 160 and len(BANDS) == 512


def low(full, law):
    assert sum(law.values()) == 1 and all(
        full[i] > 0 and p >= 0 for i, p in law.items()
    )
    assert sum(p * i for i, p in law.items()) == 4816
    assert sum(p * (i - 4816) ** 2 for i, p in law.items()) == SPREAD
    assert SPREAD <= 425**2
    a = json.loads(Path(R / "billing/low-fine.json").read_text())[64][2]
    b = next(
        v
        for n, d, v in json.loads(Path(R / "billing/low-sectors.json").read_text())
        if (n, d) == (64, 32)
    )
    c = []
    for j in range(8):
        h = [224 * max(0, i * i - j * j) for i in range(-8, 8)]
        c.append(
            [
                j * j,
                D * (sum(h) + abs(sum(x * (-1) ** k for k, x in enumerate(h)))) // 16,
            ]
        )
    for t, v in a + b + c:
        assert sum(p * max(0, i - 224 * t) for i, p in law.items()) <= F(v, D)
    print("low knots", len(a), len(b), len(c), "mean", 4816, "variance", SPREAD)


def middle(full, lo, p, key):
    assert lo % 2 == 0 and full[lo // 2] > 0 and full[HI // 2] > 0
    with (
        open(R / "certificate/joined.txt") as f,
        open(R / "certificate/multipack.txt") as g,
    ):
        ids = list(map(int, next(g).split()))
        for a, b in zip(f, g, strict=True):
            row = list(map(int, a.split()))
            if row[:4] != key:
                continue
            other = list(map(int, b.split()))
            assert other[:4] == key
            h = row[4:]
            caps = other[4:]
            assert len(h) == 32 and len(caps) == len(ids)
            polys = [[int(i == j) for i in range(32)] for j in range(32)] + [
                profile(j) for j in ids
            ]
            bound = []
            for weights, v in zip(polys, h + caps, strict=True):
                M0 = sum(w * max(lo - 896 * i, 0) for i, w in enumerate(weights))
                M1 = sum(w * max(HI - 896 * i, 0) for i, w in enumerate(weights))
                top = (F(v, D) - M0) / (M1 - M0)
                bound.append(top)
                assert p <= top
            print(
                "middle",
                key,
                "one-sided and joint prices",
                len(h),
                len(caps),
                "hit limit",
                min(bound),
                "chosen",
                p,
            )
            return
    raise ValueError(key)


@cache
def line(m, x, low, random_low):
    w = m * 4816 + 2 * low + x
    assert m * 14336 + 2 * 14336 + x <= 50 * (len(LEVELS) - 1)
    j = (w + 49) // 50
    a = (LEVELS[j + 1] - LEVELS[j - 1]) // 100
    assert a > 0
    b = min(v - 50 * i * a for i, v in enumerate(LEVELS))
    assert all(v >= 50 * i * a + b for i, v in enumerate(LEVELS))
    print("line", m, x, low, a, b)
    return a * w + b, a * a * SPREAD * (m + 2 * int(random_low))


def lower(ex2, events):
    P = loss = cost = F(0)
    for freq, terms in events:
        assert sum(n for n, *rest in terms) == 512
        mu = var = 0
        for n, *x in terms:
            a, v = line(*x)
            mu += n * a
            var += n * v
        mu0 = min(S, mu)
        err = F(isqrt(var) + 1, 2)
        if mu > S:
            err = min(err, F(var, 4 * (mu - S)))
        print("event", freq, "mean", mu, "variance", var, "shortage", float(err))
        P += freq
        loss += freq * (mu0 - EXACT * M)
        cost += freq * err
    A = loss - BETA * M
    B = G * (P + BETA / EXACT)
    assert 0 < A < B and P <= 1
    z = GAMMA / G * (A - 5 * B * ex2 - 5 * cost)
    print("lower", int(z * 10**9), "billionths")
    return z


def reference(ex2, full):
    low(full, {j: F(v, sum0) for sum0 in [sum(full)] for j, v in enumerate(full) if v})
    p = F(1, 200)
    x = 6000
    middle(full, x, p, [13808, 13870, 310, 320])
    prob = 1 - (1 - p) ** 4
    event = (
        prob,
        [(85, 5, HI, 4816, True), (267, 5, x, 4816, True), (160, 4, x, 4816, True)],
    )
    return lower(ex2, [event])


def colocated(ex2, full):
    d = 14336 - 4816
    p = F(SPREAD + 16 * 17, (d + 16) * (d + 17))
    a = 17 - (d + 17) * p
    b = (d + 16) * p - 16
    low(full, {14336: p, 4800: a, 4799: b})
    x = 9700
    middle(full, x, p, [100000, 105000, 706, 708])
    events = []
    for total in range(2, 5):
        for j in range(total + 1):
            k = total - j
            freq = comb(44, j) * comb(20, k) * p**total * (1 - p) ** (64 - total)
            terms = [
                (8 * j, 5, HI, 14336, False),
                (352 - 8 * j, 5, x, 4799, False),
                (8 * k, 4, HI, 14336, False),
                (160 - 8 * k, 4, x, 4799, False),
            ]
            events.append((freq, terms))
    return lower(ex2, events)


if __name__ == "__main__":
    full = grid(False)
    ex2 = centered(full, grid(True))
    print("independent reference low")
    v = reference(ex2, full)
    print("group low with exact mean and variance")
    u = colocated(ex2, full)
    assert min(u, v) > F(100309, 10**9)
    print("comparison only", int(v * 10**9), int(u * 10**9))

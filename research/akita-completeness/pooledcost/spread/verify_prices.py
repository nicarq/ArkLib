from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import pairwise, product
from json import loads, dumps
from math import ceil
from os import environ
from pathlib import Path

ROOT = Path(environ["TMPDIR"])
C, P, BANDS = loads(Path(environ["TARIFF"]).read_text())
Q = 2**32 - 99
assert __debug__
assert sha256(dumps([C, P]).encode()).hexdigest() == (
    "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
)


def minorants():
    for prices in P:
        tail = []
        for x in reversed(range(len(prices))):
            while len(tail) >= 2:
                a, b = tail[-1], tail[-2]
                if (prices[b] - prices[a]) * (a - x) >= (prices[a] - prices[x]) * (
                    b - a
                ):
                    break
                tail.pop()
            tail.append(x)
        for b, a in pairwise(tail):
            assert prices[b] >= prices[a]
            for x in range(a, b + 1):
                v = prices[a] * (b - x) + prices[b] * (x - a)
                assert (prices[x] - 1) * (b - a) <= v <= prices[x] * (b - a)
    print("convex minorants for four bands")


def levels():
    energy = Counter(
        (56 * sum(d * d for d in t) + 49) // 50 for t in product(range(-8, 8), repeat=4)
    )
    output = []
    inc = 0
    for cost in C + [C[-1]] * 700:
        prev = output[-1] if output else 0
        inc = max(inc, cost - prev)
        output.append(prev + inc)
    assert sum(energy.values()) == 65536 and max(energy) == 287
    return energy, output


def weak(table="weak.log", shift_center=620):
    law, guide = levels()
    mass = 2**28
    rates = [0] * (1722 + 287)
    start = 0
    rho, tv = F(2**128, Q**4), F(9, 2 * Q**2)
    for line in (ROOT / table).read_text().splitlines():
        cap, scale, *cert = map(int, line.split())
        active = {}
        for bottom in range(start, cap + 1, 8):
            end = min(cap, bottom + 7)
            idx = (4 * end + 3 + 224 + 98) // 50
            active.setdefault(idx, 4 * (P[1][bottom] - 1))
        for shift, weight in active.items():
            for j in range(len(rates)):
                rates[j] = max(
                    rates[j], (204800 * guide[j + shift] + weight - 1) // weight
                )
        start = cap + 1
        paid = [F()] * 8
        for v in range(1722):
            cost = Counter()
            for e, n in law.items():
                a, b = divmod(rates[v + e], 4096)
                cost[a] += n * (4096 - b)
                if b:
                    cost[a + 1] += n * b
            assert sum(cost.values()) == mass
            mu = F(sum((a - 30) * n for a, n in cost.items()), 50 * mass)
            remainder = tv * max(F(), F(rates[v + 287], 204800) - F(3, 5))
            penalty = 1480 * F(max(0, 50 * v - 49 - 19264 - shift_center), scale) ** 4
            if min(cost) >= 30 or max(cost) <= 30:
                value = 10**6 * (rho * max(0, mu) + remainder) - penalty
                paid = [max(u, value) for u in paid]
                continue
            prior = {0: 1}
            for k in range(1, 9):
                row = Counter()
                bound = 240 - (8 - k) * min(cost)
                for y, h in prior.items():
                    for a, n in cost.items():
                        if y + a < bound:
                            row[y + a] += h * n
                prior = row
                correction = sum((30 * k - y) * h for y, h in row.items() if y < 30 * k)
                fee = rho * (mu + F(correction, 50 * k * mass**k)) + remainder
                paid[k - 1] = max(paid[k - 1], 10**6 * fee - penalty)
        assert list(map(ceil, paid)) == cert
        print("dynamic program agrees", cap, flush=True)


def ordinary():
    grid = [*range(200, 1001, 50), 1100, 1250, 1400, 1557]
    for line in (ROOT / "bound.log").read_text().splitlines():
        if not line.startswith("knots "):
            continue
        band, _, *budgets = map(int, line.split()[1:])
        m = 4 if band == 1 else 5
        offset = 19264 + 4816 * (band < 2) + 224 * (band in (1, 2)) + m - 1
        peaks = [(0, 1)] * 76273
        for j, level in reversed(list(enumerate(C))):
            first = max(2050, -(-(50 * j - 49 - offset - 76272) // m))
            for e in range(first, 7601):
                w = m * (P[band][e] - 1)
                if 3 * w >= 5 * level:
                    break
                k = 50 * j - 49 - offset - m * e
                assert k > 1557
                if level * peaks[k][1] >= w * peaks[k][0]:
                    peaks[k] = level, w
        for h, b in zip(grid, budgets, strict=True):
            assert b > 0
            den = b**4 * 5000
            for k, (p, w) in enumerate(peaks):
                if p:
                    assert (5 * p - 3 * w) * den <= 37 * w * ((k - h) * 10000) ** 4
        print("reverse tariff scan agrees", band, len(budgets), flush=True)


if __name__ == "__main__":
    minorants()
    weak()
    ordinary()

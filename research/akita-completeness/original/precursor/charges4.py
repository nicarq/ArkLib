import sys
from functools import cache
from math import ceil, comb, factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
import bias
from law import F, sqrt_up

assert __debug__
RANK = (0, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 20, 20)
UNIT = 10**34


def atoms(A, W, V, m):
    d = F(1, 5 * A)
    b = max(F(1, 8) + d, F(W, 4 * A))
    c = max(d, F(W, 8 * A))
    z = bias.power([1, d] + [F(V, A * A)] * (m - 1), 8)
    e = [v / F(8) ** i for i, v in enumerate(z)]
    out = [(UNIT, UNIT, UNIT)]
    for k in range(1, m + 1):
        c = min(c, e[k] if k % 2 == 0 else sqrt_up(e[k - 1] * e[k + 1]))
        if k == 2:
            b = min(b, (F(1, 8) + d) ** 2 + F(V, 4 * A * A))
        out.append((UNIT, ceil(UNIT * b), ceil(UNIT * c)))
    return out


@cache
def weights(occ, singles):
    t = sum(occ)
    if not t:
        return int(singles == 0)
    j = occ[0]
    u = occ.count(j)
    n = len(occ)
    if singles > n:
        return 0
    a = factorial(t) // (factorial(t - j * u) * factorial(j) ** u)
    return a * sum(
        comb(singles, k)
        * comb(n - singles, u - k)
        * 2 ** (j * (u - k))
        * weights(occ[u:], singles - k)
        for k in range(max(0, u + singles - n), min(u, singles) + 1)
    )


def weight(occ):
    n = len(occ)
    return sum(
        comb(4, k) * comb(12, n - k) * weights(occ, k)
        for k in range(max(0, n - 12), min(n, 4) + 1)
    )


def step(cost, prices):
    z = {}
    for r, (a, b) in cost.items():
        for k, x in enumerate(prices):
            c, d = z.get(r + k, (0, 0))
            z[r + k] = (max(c, a * x), max(d, b * x + (r + 1) * a * UNIT))
    return z


def hits(high, m, ranks=RANK):
    prices = atoms(4090, 235, 690**2, m) if high else atoms(13000, 760, 760**2, m)
    bill = [0] * (m + 1)
    total = [0] * (m + 1)

    def walk(occ, k, last, state):
        n = len(occ)
        c = weight(occ)
        total[k] += c
        u = max(b for a, b in state.values())
        bill[k] += c * min(u, UNIT**n) * UNIT ** (16 - n)
        if n < 16:
            for j in range(1, min(m - k, last) + 1):
                dst = {
                    r: v for r, v in step(state, prices[j]).items() if r >= ranks[n + 1]
                }
                if dst:
                    walk(occ + (j,), k + j, j, dst)

    walk((), 0, m, {0: (1, 1)})
    assert total == [28**i for i in range(m + 1)]
    return [F(z, UNIT**16 * total[i]) for i, z in enumerate(bill)]

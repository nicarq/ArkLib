from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from grouped import raw, tile
from threeactive import C, D, o

assert __debug__

LIMITS = {
    9: (63400, 58250, 54650),
    10: (69050, 63550, 59750),
}


def thresholds(n):
    return tuple((x, 50 * (bisect_right(o.U, C[x // 50]) - 1)) for x in LIMITS[n])


def costs(n):
    m = 80 if n == 10 else 432
    t, u, v = (a // 50 for a in LIMITS[n])
    assert 0 < v < u < t
    return (
        (m - 2) * C[v] + C[t] + C[u] + D[t] + D[u] - 2 * D[v],
        D[v],
    )


def groups():
    by_tile = {}
    for r in raw:
        for b in range(10):
            k = (r - 16 + b // 4) % 7
            assert by_tile.setdefault(tile(r, b), k) == k
    assert set(by_tile) == set(range(64))
    assert {by_tile[j] for j in range(10)} == {0, 1, 2}
    lengths = sorted(Counter(by_tile.values()).values())
    assert lengths == [6, 8, 10, 10, 10, 10, 10]
    rho = Q(2**32, 2**32 - 99)
    assert rho**2560 < Q(1001, 1000)
    cost = Q(1, 2**18000)
    cost += Q(1001, 1000) * sum(comb(8 * m, 5) for m in lengths) / 2**170
    assert cost * 2**136 < Q(755, 100000)
    assert (cost * 2**136 + Q(6, 80)) < Q(85, 1000)


def replay():
    groups()
    lean = (
        (Path(__file__).resolve().parents[1] / "ThresholdLaw.lean")
        .read_text()
        .splitlines()
    )
    margin = {9: (23, 34, 0), 10: (23, 33, 0)}
    assert o.U[0] == C[0] == D[0] == 0
    assert len(C) >= len(o.U)
    assert all(c + d >= u for c, d, u in zip(C, D, o.U))
    assert sorted(D) == D
    v, w = costs(9)
    x, y = costs(10)
    assert w <= y
    price = Q(v + x + 16 * w + 12 * y, 512 * 10**9)
    print("bill", price, float(price), costs(9), costs(10))
    assert price < Q(39, 40)
    for n, m in [(9, 432), (10, 80)]:
        for k, (t, u) in enumerate(thresholds(n), 1):
            assert t % 50 == u % 50 == 0
            assert o.U[u // 50] <= C[t // 50] < o.U[u // 50 + 1]
            q = max(
                Q(o.tails(n)[t + 1 - 1024], o.G), Q(o.tails(n - 1)[u + 1 - 1024], o.G)
            )
            p = Q(1, 80 * comb(m, k) * 2**136)
            assert q**k <= p
            bits = (p // q**k).bit_length() - 1
            assert bits == margin[n][k - 1]
            label = ("ten" if n == 10 else "nine") + "₁₂₃"[k - 1]
            assert (
                f"def {label} : Row := ⟨{t}, {u}, {C[t // 50]}, {D[t // 50]}⟩" in lean
            )
            print(n, k, t, u, p.denominator, bits)


if __name__ == "__main__":
    replay()

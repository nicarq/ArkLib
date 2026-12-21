import sys
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from certificate import CAPS, GRID, MASS, SCALES, UNIT, equal_prices, prices, ratios


def reference(values):
    law = Counter()
    for r, mass in values:
        p, z = divmod(r, MASS)
        law[p] += mass * (MASS - z)
        law[p + 1] += mass * z
    n = sum(law.values())
    assert n == 16**4 * MASS
    total = sum(j * v for j, v in law.items())
    assert total == sum(x * m for x, m in values)
    chain = {0: 1}
    output = []
    for k in range(1, 9):
        result = Counter()
        for a, m in chain.items():
            for b, l in law.items():
                if a + b < 240:
                    result[a + b] += m * l
        chain = result
        below = sum(max(0, 30 * k - x) * m for x, m in chain.items())
        output.append(F(total - 30 * n, 50 * n) + F(below, 50 * k * n**k))
    return output


def physical(guide, rates):
    total = 0
    for band in range(4):
        m = 4 if band == 1 else 5
        for cap, profile in ratios(band, guide, rates):
            if cap not in (6000, 14336):
                continue
            for t in range(cap, -1, -1):
                image = m * t + m - 1
                extra = 224 if band in (1, 2) else 0
                y = (173 * t + 29171) % 86017
                u = (23 * t + 4816) % 14337 if band < 2 else 0
                budget = profile[-(-y // 50) - (-u // 50)] * m * (rates[band][t] - 1)
                if band < 2:
                    j, d = divmod(image + extra + y + u + 49, 50)
                    cost = (50 - d) * guide[j] + d * guide[j + 1]
                    assert cost * UNIT <= budget * 50
                else:
                    cost = guide[-(-(image + extra + y) // 50)]
                    assert cost * UNIT <= budget
                total += 1
            if band < 2:
                if cap == 6000:
                    j, threshold = [(410, 72), (403, 15)][band]
                    values = [(profile[j + (u + 49) // 50], w) for u, w in GRID]
                    q = 4294967197
                    exact = F(2**128, q**4) * reference(values)[3]
                    exact += F(9, 2 * q**2) * max(0, F(values[-1][0], 204800) - F(3, 5))
                    gap = 10**6 * exact - 1480 * F(50 * j - 49 - 19664, 1600) ** 4
                    assert threshold - 1 < gap <= threshold
                for i in [364, 400, 432, 505, 700]:
                    values = [(profile[i + (u + 49) // 50], w) for u, w in GRID]
                    assert reference(values) == equal_prices(values)
    print(
        "price comparisons", total, "direct convolutions", 22, "failed reduced fees", 2
    )


def diagonal():
    tested = 0
    strict = 0
    for k in range(2, 5):
        for x in product(range(4), repeat=k):

            def price(z):
                k = len(z)
                return sum(
                    max(0, sum((a + b) ** 2 for a, b in zip(z, u)) - 6 * k)
                    for u in product((0, 2), repeat=k)
                )

            actual = k * price(x)
            upper = sum(price([a] * k) for a in x)
            assert actual <= upper
            strict += int(actual < upper)
            tested += 1
    assert strict
    print("diagonal comparisons", tested, "strict", strict)


def ceiling(path):
    found = {}
    for line in Path(path).read_text().splitlines()[2:]:
        i, cap, scale, *delta = map(int, line.split())
        assert len(delta) == (8 if i < 2 else 1)
        assert delta == sorted(delta, reverse=True)
        found[i, cap, scale] = delta
    assert len(found) == len(SCALES) * (2 * len(CAPS) + 2)
    assert found[0, 6000, 1600][3] == 72 and found[1, 6000, 1600][3] == 15
    assert all(found[i, 14336, 1600] == [0] for i in (2, 3))
    rows = []
    for line in Path(__file__).with_name("README.md").read_text().splitlines():
        if line.startswith(("| 0 |", "| 1 |")):
            rows.append(tuple(int(x) for x in line.split("|")[1:-1]))
    wanted = [(i, cap, *found[i, cap, 1600]) for i in (0, 1) for cap in CAPS]
    assert rows == wanted
    print("fee rows", len(found), "displayed rows", len(rows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    guide, rates, _ = prices(sys.argv[1])
    ceiling(sys.argv[2])
    diagonal()
    physical(guide, rates)

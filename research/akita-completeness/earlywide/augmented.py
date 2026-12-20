from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from check import MASK_BITS, Q, layout

if not __debug__:
    raise RuntimeError("Enable assertions.")


def exponent(p):
    assert 0 < p < 1
    return (p.denominator // p.numerator).bit_length() - 1


def concentration():
    for m in (16, 128):
        hist = Counter((a + b) % (2 * m) for a, b in product(range(m), repeat=2))
        fourth = F(sum(x * x for x in hist.values()), m**4)
        assert fourth == F(2 * m * m + 1, 3 * m**3)
        assert 2 * (m * fourth) ** 2 < 1
        two_copy_peak = max(hist.values())
        assert 2 * F(two_copy_peak, m**2) ** 2 * m * m > 1
        print("four-interval collision", m, fourth)
    for n in (4, 8, 16):
        weights = [(1, 3, 5, 7), (1, 1, 3, 1)]
        m = n // 2
        for v in weights:
            hist = Counter(
                sum(x * y for x, y in zip(row, v)) % n
                for row in product(range(m), repeat=4)
            )
            assert 3 * max(hist.values()) <= 2 * m**3 + m
    print("unequal multiplier tests passed, two-copy bound rejected")


def partials():
    slots = [[] for _ in range(6)]
    for i in range(1024):
        for u in range(11):
            b, c = divmod(11 * i + u, 8)
            r, j = divmod(b, 256)
            slots[r].append((i, u, j, c))
    assert all(len(a) == 2048 for a in slots[:5])
    assert max(i for row in slots[:5] for i, u, j, c in row) == 930
    losses = []
    counts = []
    for r in range(5):
        items = Counter(i for i, u, j, c in slots[r])
        complete = sum(n == 11 for n in items.values())
        counts.append(complete)
        assert all(0 <= j < 256 and 0 <= c < 8 for i, u, j, c in slots[r])
        losses.append(F(8 ** (2048 * r), Q ** (64 * complete)))
    assert counts == [186, 185, 185, 185, 185]
    assert all(11 * i >= 5 * 2048 for i in range(1020, 1024))
    fee = 2 * Q**120 * sum(losses)
    print(
        "complete E0 rows, loss bits after both factors and all points",
        counts,
        exponent(fee),
    )
    assert fee < F(1, 2**350000)
    return fee


def augmented():
    columns = [[] for _ in range(60)]
    for h in range(512):
        rows = {((30 * h + k) // 256) for k in range(30)}
        for d in range(5):
            c = 5 * h + d
            first, last = 6 * c // 256, (6 * c + 5) // 256
            if first == last == min(rows):
                columns[first].append(c)
    margins = []
    density = F(2**32, Q) ** (4 * 9 * 2048)
    assert density < 2
    for r, cells in enumerate(columns):
        assert len({c // 5 for c in cells}) <= 9
        triples = Counter(c % 5 == 4 for c in cells)
        margin = 15 * triples[False] + 9 * triples[True] - 6 * (r + 5)
        margins.append(margin)
    assert min(margins) == 168 and margins.index(168) == 59
    loss = F(240 * Q**120, 2 ** (1024 * min(margins)))
    print(
        "twice the least margin and exponent with all masks",
        min(margins),
        exponent(loss * 2**MASK_BITS),
    )
    assert loss * 2**MASK_BITS < F(1, 2**37112)
    assert loss * 2**64 < F(1, 2**168120)
    return loss


def total():
    layout(Path(__file__).resolve().parents[1])
    tail = F(128**920 * 17**103, Q**230)
    assert tail < F(1, 2**498)
    full = F(1, 2 ** (498 * 2048 - 11))
    assert full < F(1, 2**1_000_000)
    concentration()
    partials()
    opening = F(1, 2**350000)
    loss = augmented()
    for a, b in ((MASK_BITS, 16714), (64, 147722)):
        combined = full + opening + loss * 2**a + F(1, 2**b)
        assert combined < F(1, 2 ** (b - 1))
        print("full count for mask exponent", a, "outside 2^-", b - 1)
    assert 2**11 * tail + F(1, 2**5220) < F(1, 2**487)
    print("local split count outside 2^-487")


if __name__ == "__main__":
    total()

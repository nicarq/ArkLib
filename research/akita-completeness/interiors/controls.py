from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

from cube_bound import upper
from cube_three import bound

Q = 2**32 - 99
N = 1024


def cube_exact(base, levels, gap):
    total = 0
    modulus = base**levels - gap
    for a, b, c, d in product(range(gap, base**levels), repeat=4):
        vertices = (a, b, c, d, b + c - a, b + d - a, c + d - a, b + c + d - 2 * a)
        canonical = [(x - gap) % modulus + gap for x in vertices]
        success = all(
            sum(
                sign * ((x // base**j) % base)
                for sign, x in zip((1, -1, -1, -1, 1, 1, 1, -1), canonical)
            )
            == 0
            for j in range(levels)
        )
        total += success
    return total


def cube_controls():
    for base, levels, gap in [(2, 4, 1), (2, 4, 3), (3, 2, 2), (4, 2, 3), (5, 2, 2)]:
        actual = cube_exact(base, levels, gap)
        count, denom = bound(base, levels, gap)
        assert 0 < actual <= count
        assert bound(base, levels, 0)[0] == cube_exact(base, levels, 0)
        print("order 3", base, levels, gap, "direct hits", actual, "upper hits", count)
    count, denom = bound(16, 8, 99)
    assert count == 4310388124879127346294362976003323888
    assert denom == Q**4
    assert count**10 * 2**63 < denom**10
    print("order 3 full count upper", count, "denominator", denom)
    p3 = Fraction(count, denom)
    p4 = upper(4, 3, 3)
    p5 = upper(5, 3, 2)
    families = 14 * (N + 1) ** 4 + 180
    assert families < 2**45
    for d, p, words, choices, bits in [
        (3, p3, 192, families, 139),
        (4, p4, 512, 180, 147),
        (5, p5, 1024, 14, 165),
    ]:
        assert choices * p ** (words // 2) * 2 ** (bits * 2 ** (d - 1)) < 1
        print("order", d, "words", words, "choices", choices, "mean bits", bits)
    assert sum(Fraction(1, 2**b) for b in (139, 147, 165, 144)) < Fraction(1, 2**138)
    assert 10 * 2**94 * 2**40 * 1003291 < 10**6 * 2**138


def moments():
    for k, bits in [(16, 48), (32, 52)]:
        ways = [1]
        for _ in range(2 * k):
            partial = [0] * (len(ways) + 15)
            for i, x in enumerate(ways):
                for j in range(16):
                    partial[i + j] += x
            ways = partial
        assert ways[15 * k] ** 8 * 2**bits < Q ** (2 * k)
        assert 2 * (32 * k) ** 2 < Q and 15 * k < Q
    slopes = 32 * (2 * 383 + 8) + 4 * N + 2 * 383
    assert slopes == 29630
    cases = [
        (2, 48, 16, 32 * 2 * N + 2 * 42),
        (3, 48, 16, 32 * 4 * N + 4 * 42),
        (2, 52, 32, 32 * 2 * N + slopes),
    ]
    assert sum(comb(128, i) * (Q - 1) ** i for i in range(1, 13)) < 2**450
    assert 60 * 2**9 * 2**9 * 4 * 9**4 * (N + 1) ** 4 < 2**85
    for rank, bits, k, labels in cases:
        saving = rank * N * bits - labels - 2 * k * 144 - 450 - 85
        assert saving >= 1500
        print(
            "monomial or short chart",
            rank,
            k,
            "label bits",
            labels,
            "union saving",
            saving,
        )
    assert 3 * 2**1440 < 2**1500


def ranks():
    tally = Counter()
    for e in (0, 2):
        for i in range(8):
            t = i + e // 2
            if t == 0:
                continue
            if i == 0:
                tally["endpoint"] += 1
            elif e == 0 and i == 1:
                tally["single"] += 1
            elif i <= 2:
                tally["small"] += 1
            else:
                tally["general"] += 1
                assert i > e
                for u in range(i):
                    for v in range(e + 1):
                        k = u + v
                        if k == 0:
                            continue
                        whole = u == i - 1 and v == e
                        total = t if whole else (2 * (1 + u) + v) // 2 + 1
                        quotient = max(total - 2, 1)
                        assert 2 * quotient >= k
    print("terminal core sizes", dict(tally))


if __name__ == "__main__":
    cube_controls()
    moments()
    ranks()

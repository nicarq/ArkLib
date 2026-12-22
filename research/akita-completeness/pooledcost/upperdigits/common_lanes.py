from fractions import Fraction as F
from itertools import combinations, product

from erased import Q, exponent, intervals, q, stricter_masks
from guarded import restricted
from pairs import PENALTY


def substitutions(cap):
    charges = []
    assert 2 * 1024 * 2048 * 99 < q and F(q, q - 1) ** 8 < 2
    for d in range(cap + 1):
        for k in range(d // 2 + 1):
            s = 2 * (1408 - 96 - 11 * k) - 2048 + d - 10
            assert s == 566 + d - 22 * k and (1024 * s - 2558) // 256 == 4 * s - 10
            v = F(q**16, 4 ** (4 * s - 10)) * PENALTY ** (4 * (d - 2 * k))
            assert 0 < v < 1
            charges.append(4 * v / (1 - v))
    print("B0 cap, cases, exponent", cap, len(charges), exponent(max(charges)))
    assert max(charges) < F(1, 2**100)


def openings(cap):
    assert cap <= 55
    k = 2 * (11774 + 1024 * cap + 764) // 192 + 1
    assert k * 192 > 2 * (11774 + 1024 * cap + 764)
    lost, cost = restricted(k)
    total = lost + 3 * cost + F(480, q**16)
    print("block 15 quota and exponent", k, exponent(total))
    assert total < F(1, 2**100)


def ratios():
    vertices = list(product((0, 1), repeat=3))
    n = 0
    for u, v, w in combinations(vertices, 3):
        a, b = [[x - y for x, y in zip(u, z, strict=True)] for z in (v, w)]
        assert any(
            abs(a[i] * b[j] - a[j] * b[i]) == 1 for i, j in combinations(range(3), 2)
        )
        n += 1
    assert n == 56
    assert F(28, Q - 2) < F(1, 2**123)
    assert F(56, (Q - 2) ** 2) < F(1, 2**250)
    print("point triples with a unit minor", n)


def distance(cap, n, t, goal):
    z = F(7, 100)
    assert ((1 + 2 * z) / 3) ** 30 >= z**11
    miss = (
        8
        * 20
        * 3**645
        * (3 / (1 - z)) ** 251
        * (1 + 2 * z) ** 4816
        / (2 ** (43 * 129) * z**t)
    )
    erased = 18 * (3322 + 1024 * cap)
    e = erased * F(59, 9100)
    d = n * t - F(11, 30) * e
    rate = F(132, 86)
    value = (F(91, 10) - rate) * d - rate * e
    saved = value.numerator // value.denominator
    early = F(2) ** (128 * (504 - 410) - saved) * F(17, 16) ** 504
    total = miss + early + F(1, 2**393) + F(1, q**20)
    print(n, t, exponent(miss), saved, exponent(early), exponent(total))
    assert total < F(1, 2**goal)


def main():
    cap = 40
    assert q == 2**32 - 99 and Q == q**4 and PENALTY == F(63, 100) * 2**22
    substitutions(cap)
    openings(cap)
    ratios()
    stricter_masks()
    print("point power, first and last erasure")
    intervals(9100, 59, 29)
    print(
        "active positions, threshold, distance, extracted bits, early and total exponents"
    )
    distance(cap, 7, 728, 388)
    distance(cap, 6, 785, 170)
    squared = F(1, 2**194) + F(1, 2 ** (123 + 85)) + F(1, 2**250)
    assert squared < F(1, 2**192)
    assert F(6, Q) + F(1, 2**29) + F(1, 2**41) < F(1, 2**28)
    print("squared and bias exponents", exponent(squared), exponent(squared) // 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

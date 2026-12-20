from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt

from monomial_graph import Q, q, squared_norm


def padded_test():
    def cost(m):
        return F(sum(a * a for a in m), sum(m)) if sum(m) else F(0)

    for big in product(range(5), repeat=4):
        for sub in product(*(range(a + 1) for a in big)):
            assert cost(sub) <= cost(big) + sum(big) - sum(sub)
    print("padding verified on all ordered four-cell counts up to four")


def collision_test(n, base, digits):
    def label(x, y):
        return tuple(
            (y // base**k) % base - (x // base**k) % base for k in range(digits)
        )

    for a in range(1, n):
        for b in range(n):
            edges = defaultdict(Counter)
            answer = F(0)
            for delta in range(n):
                counts = defaultdict(Counter)
                for x in range(n):
                    y = (x + delta) % n
                    t = label(x, y)
                    z = label((a * x + b) % n, (a * y + b) % n)
                    counts[t][z] += 1
                    edges[t][z] += 1
                norm = sum(
                    F(sum(e * e for e in row.values()), row.total())
                    for row in counts.values()
                )
                total = 0
                for left in counts.values():
                    for right in counts.values():
                        shifted = Counter()
                        for u, i in left.items():
                            for v, j in right.items():
                                shifted[tuple(x - y for x, y in zip(u, v))] += i * j
                        total += max(shifted.values())
                assert total <= n * norm
                answer += norm
            assert answer == sum(
                F(sum(e * e for e in row.values()), row.total())
                for row in edges.values()
            )
    print("edge conditioning and arbitrary difference tests", n, base, digits)


def round_up(v):
    s = 1 << 100
    a = isqrt(v.numerator * s * s // v.denominator) + 1
    assert (a - 1) ** 2 * v.denominator <= v.numerator * s * s < a * a * v.denominator
    return F(a, s)


if __name__ == "__main__":
    padded_test()
    collision_test(7, 2, 3)
    collision_test(13, 4, 2)
    moment = (
        squared_norm(16, 8, 99, False) * squared_norm(16, 8, 99, True) / (q**2 * Q**4)
    )
    cost = F(Q, q) ** 2 * round_up(moment) + F(Q**2 - q**2, q**2)
    print("scalar collision cost", cost)
    assert cost**128 * 2 ** (4 * 98) < 1
    assert cost**256 * 2 ** (4 * 196) < 1
    shapes = 2 * 9 * 8 * 8 * 2048 * q
    assert shapes < 2**54
    total = F(251, 250) * 10 * shapes * (F(48, 2**98) + F(2**94, 2**196))
    assert total < F(1, 2**34)
    print("128 words below 2^-98, 256 below 2^-196, total below 2^-34")

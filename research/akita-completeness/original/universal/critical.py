from collections import Counter
from fractions import Fraction as R
from itertools import combinations
from math import comb, log2

from rawface import CAPS, ORDINARY, eta, faces, q

assert __debug__


def audit_geometry():
    assert q % 16 == 13 and all(q % d for d in range(2, 65537))
    centers = (0, 7, 25, 30)
    stars = [{x, *(x ^ (1 << i) for i in range(5))} for x in centers]
    assert len(set.union(*stars)) == 24
    for triple in combinations(range(8), 3):
        distances = Counter(min(j - i, 8 + i - j) for i, j in combinations(triple, 2))
        assert 1 in distances.values()
    basis = [{0: 1}, *({i: 1, 8 - i: -1} for i in range(1, 4))]
    for i, left in enumerate(basis):
        for j, right in enumerate(basis):
            coeffs = [0] * 8
            for a, x in left.items():
                for b, y in right.items():
                    coeffs[(a + b) % 8] += x * y * (-1 if a + b >= 8 else 1)
            if i and j:
                assert coeffs[0] == 2 * (i == j)
            expected = [0] * 8
            for k in range(4):
                if i * j == 0:
                    c = int(i + j == k)
                else:
                    c = (
                        (1 + (i == j)) * (abs(i - j) == k)
                        + (i + j == k)
                        - (8 - i - j == k)
                    )
                for a, x in basis[k].items():
                    expected[a] += x * c
            assert coeffs == expected
    for u in range(2, 16):
        assert 15 * u + 15 < q
        assert 15 // u + 1 <= 8
    assert 8 * 2 + 1 < q**4


def energy(a):
    x = a * pow(2, -1, q) % q
    if x > sum(7 * 16**i for i in range(8)):
        x -= q
    s = 0
    for _ in range(8):
        d = (x + 8) % 16 - 8
        x = (x - d) // 16
        s += d * d
    assert not x
    return s


def price(ws):
    f = [1]
    for n in range(1, 9):
        for w in ws:
            g = [0] * (len(f) + 64 * w)
            for i, count in enumerate(f):
                for k in range(-8, 8):
                    g[i + w * k * k] += count
            f = g
        assert sum(f) == 16 ** (4 * n)
        yield f


def line(ws):
    return (
        sum(
            R(
                comb(8, a) * sum(h[b // 28 - 64 * (8 - sum(ws)) * a + 1 :]),
                16 ** (4 * a),
            )
            for a, (h, b) in enumerate(zip(price(ws), CAPS, strict=True), 1)
        )
        * eta**4
    )


def charges():
    faces()
    audit_geometry()
    assert CAPS[:2] == [28 * 8 * 64, 28 * 8 * 64 * 2]
    assert max(energy(a) for a in range(-32, 33)) == 144
    assert 28 * 8 * 144 <= min(CAPS[2:])
    Q = q**4
    L = line([2, 2, 2, 1])
    G = line([2, 2, 2, 2])
    W = max(4 * max(L, G), 32 * G + R(16, q))
    N = 13 * 8
    prior = N * 16 * (6 * R(10, 16**4) ** 4 + 2 * R(31**8 * 16**2, 2**126)) * eta**128
    costs = [
        R(1, 2**319),
        prior * R(36 * N, Q),
        15 * ORDINARY,
        R(N * 36 * 36, Q**2),
        N * 2 * 36 * (W + R(128, Q)) / Q,
    ]
    return costs


if __name__ == "__main__":
    costs = charges()
    assert sum(costs) * 2**136 < R(1, 80)
    assert R(967, 1000) + R(1, 64) + R(1, 2**14) < R(98425, 100000)
    print("negative log2 costs", [-log2(v) for v in costs], "joint", -log2(sum(costs)))

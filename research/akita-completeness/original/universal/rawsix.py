from fractions import Fraction as F
from math import comb, factorial, log2

from rawface import address, eta, q
from rawspecial import CAP, review

assert __debug__
Q = q**4
R = 13
T = 8 * R
N = 16 * R
C = [14336, 28672, 40500, 50350, 59220, 67160, 74120, 80250]
X = [0, 0, 13, 21, 23, 28, 33, 37]


def grid(weights):
    h = [1]
    for n in range(1, 9):
        for w in weights:
            g = [0] * (len(h) + 64 * w)
            for k in range(-8, 8):
                j = w * k * k
                for i, v in enumerate(h):
                    g[i + j] += v
            h = g
        assert sum(h) == 16 ** (len(weights) * n)
        yield h


def test(weights, denom, hinge=False):
    m = len(weights)
    out = []
    for n, (h, b, x) in enumerate(zip(grid(weights), C, X), 1):
        c = b // denom - (224 // denom - sum(weights)) * 64 * n
        if not hinge:
            p = F(sum(h[c + 1 :]), 16 ** (m * n))
        elif n >= 3:
            z = CAP[n - 3]
            c = (13 * b - 28 * (64 * n - z)) // (28 * 13)
            if sum(weights) == 7:
                c -= z
            p = F(
                sum((j - c + x) * v for j, v in enumerate(h[c - x + 1 :], c - x + 1)),
                x * 16 ** (m * n),
            )
        else:
            assert b == 14336 * n
            p = 0
        out.append(comb(8, n) * p * eta**m)
    return out


def geometry():
    triples = []
    for j in range(4):
        triples.append(tuple(4 * k for k in range(4) if j != k))
        triples.append(tuple(4 * j + i for i in (1, 2, 3)))
    for t in range(16):
        assert sum(
            1 if s % 2 == 0 else 6 for s, b in enumerate(triples) if t in b
        ) == 3 * (1 + (t % 4 != 0))
    for r in range(16, 29):
        for a in range(0, 1024, 64):
            for banks in triples:
                inds = [
                    4 * t + j + 64 * k
                    for t in banks
                    for k in range(2)
                    for j in range(4)
                ]
                z = [address(r, a + i, j) for i in range(48) for j in inds]
                assert len(set(z)) == len(z) and len({w for w, d in z}) == 144
                assert len({w // 2048 for w, d in z}) == 1
                assert 0 <= min(z)[0] and max(z)[0] < 109 * 2048
    assert eta**2048 < 2
    assert 8 * 2 * 16 * T * q**144 * 8**256 * 2**320 < 2**5888


def prices():
    d = F(1, 2**16)
    rank = 3 * d**10 + d**18 + d**16 + d**24 + (d + d**2) ** 16
    reg = T * factorial(6) * sum(test([1] * 24, F(28, 3)))
    ptest = eta**144 * (T * 3 * 6 * (10 * d) ** 4 + N * 31**8 * 16**2 * F(1, 2**126))
    fail = ptest * 8 * 49 / Q
    roots = factorial(16) * 30**4 // factorial(12)
    goodlow = (
        F(1, Q)
        * T
        * 3
        * 25
        * 2
        * roots
        * (
            16 * sum(test([2] * 3 + [1] * 9, 14))
            + 70 * sum(test([2] * 4 + [1] * 8, 14))
        )
    )
    high = (
        R
        * sum(
            max(8 * a, 32 * b)
            for a, b in zip(test([2, 2, 2, 1], 28, True), test([2] * 4, 28, True))
        )
        / Q
    )
    high2 = R * 8 * 24 * 100 * sum(test([1] * 8, 28, True)) / Q
    separate = R * comb(16, 2) * 8 * review() ** 2 * eta**128 / Q
    conic = F(N * 2 * 4, Q * (q - 1))
    return [
        F(1, 2**318),
        T * eta**144 * rank,
        reg,
        fail,
        goodlow,
        high,
        high2,
        separate,
        conic,
        F(2**50, Q**2),
    ]


if __name__ == "__main__":
    geometry()
    assert all(b - a >= c - b for a, b, c in zip([0] + C, C, C[1:]))
    p = prices()
    print(C)
    print([-log2(x) for x in p], -log2(sum(p)))
    assert sum(p) < F(1, 2**146)

from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from degree import a, b, S, gamma, g
from levels import finite, cap2, rho


def q(j, L):
    if L is None:
        return (1 - rho) * rho ** (j - 1)
    assert 1 <= j <= L
    return F(2 ** (L - j), 2**L - 1)


def level(randbelow, L):
    if L is None:
        j = 1
        while randbelow(40) < 19:
            j += 1
        return j
    assert L >= 1
    return L + 1 - (1 + randbelow(2**L - 1)).bit_length()


def hinge(x, p):
    return max(x - p, F(0))


def details(p, R, x, y, X, Y, j, L):
    n = 2**j
    u, v = 2 * F(x, n), 2 * F(y, n)
    B = R * F(X + Y, n)
    C = R * ((hinge(u, p) + hinge(v, p)) / 2 - hinge((u + v) / 2, p))
    return B, C, B - C / q(j, L)


def score(V, xD, draw, randbelow, L=22):
    V, xD = F(V), F(xD)
    C = S - a * V
    price = b * V
    if price >= C or xD >= F(99, 100):
        return F(0)
    m = min(F(5), 1 / (1 - xD))
    R = gamma / g * m * C
    p = price / C
    j = level(randbelow, L)

    def half():
        x = y = F(0)
        for _ in range(2 ** (j - 1)):
            z = draw() / C
            assert 0 <= z <= 1
            x += z
            y += hinge(z, p)
        return x, y

    x, X = half()
    y, Y = half()
    return details(p, R, x, y, X, Y, j, L)[2]


def law(i, p, R, rows, L):
    theta = sum(x * w for x, w in rows)
    target = R * hinge(theta, p)
    B0 = sum(R * hinge(x, p) * w for x, w in rows)
    d = {(x, hinge(x, p)): w for x, w in rows}
    mean = S2 = F(0)
    prior = B0
    for j in range(1, L + 1):
        e = defaultdict(F)
        h = J = A2 = F(0)
        for (x, X), (y, Y) in product(d, d):
            w = d[x, X] * d[y, Y]
            e[x + y, X + Y] += w
            B, C, T = details(p, R, x, y, X, Y, j, L)
            h += w * R * hinge(F(x + y, 2**j), p)
            J += w * C
            A2 += w * C * C
            mean += q(j, L) * w * T
            S2 += q(j, L) * w * T * T
        assert sum(e.values()) == 1 and J == prior - h
        assert A2 <= R**2 * p * (1 - p) / (4 * (2**j - 1))
        assert A2 <= cap2(j)
        prior = h
        d = e
    e, n, u, v = finite(L)
    assert prior == mean and target <= mean <= target + F(e, 10**9)
    assert S2 <= F(12375, 1000) * target + u + v
    print(i, L, "target, mean, second moment", float(target), float(mean), float(S2))


def test():
    for L in range(1, 11):
        counts = defaultdict(int)
        for i in range(2**L - 1):
            counts[level(lambda _: i, L)] += 1
        for j in range(1, L + 1):
            assert F(counts[j], 2**L - 1) == q(j, L)
    for i, (V, xD, rows) in enumerate(
        [
            (7726610880, F(4, 5), [(F(0), F(1, 3)), (F(1), F(2, 3))]),
            (
                509958579976,
                F(1, 10),
                [(F(0), F(1, 3)), (F(1, 300), F(1, 2)), (F(1, 60), F(1, 6))],
            ),
            (
                425702768800,
                F(43, 50),
                [(F(0), F(1, 2)), (F(1, 4), F(1, 6)), (F(1), F(1, 3))],
            ),
            (841579108000, F(0), [(F(1, 2), F(1, 4)), (F(1), F(3, 4))]),
        ]
    ):
        C = S - a * V
        p = b * V / C
        R = gamma / g * min(F(5), 1 / (1 - xD)) * C
        if i == 2:
            rows = [(F(0), 1 - p), (F(1), p)]
        for L in (2, 4):
            law(i, p, R, rows, L)
        for x, w in rows:
            assert score(V, xD, lambda: C * x, lambda _: 0, L=3) == R * hinge(x, p)
            assert score(V, xD, lambda: C * x, lambda _: 39, L=None) == R * hinge(x, p)
    print(
        "level weights, mean, squared correction, second moment and constant draws verified"
    )


if __name__ == "__main__":
    test()

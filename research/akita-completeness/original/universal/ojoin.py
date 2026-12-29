from fractions import Fraction as F
from functools import cache
from math import comb, factorial

from ocert import ortho, shift
from owind import cost

D = 20
q = 2**32 - 99


@cache
def scaled(w):
    B = [1]
    for i in range(1, D + 1):
        a = [(2 * d * d - 43) ** i for d in range(-8, 8)]
        z = sum(abs(a[(j + 1) % 16] + a[(j - 1) % 16] - 2 * a[j]) for j in range(16))
        B.append((w * z + 32 * max(map(abs, a)) + 32 * 2**i - 1) // (32 * 2**i))
    B[1] = w
    v = [1]
    for u in [1] * 32 + [2] * 96:
        v = [
            sum(
                comb(i, j) * k * B[i - j] * u ** (i - j)
                for j, k in enumerate(v[: i + 1])
            )
            for i in range(D + 1)
        ]
    return v


@cache
def polys():
    return ortho(D // 2)


def fit(t, w):
    L = scaled(w)
    good = []
    for a, v in polys():
        y = shift(a, t)
        if min(y) < 0 or y[0] <= 0:
            continue
        c = shift(a, 4816)
        m = v * 2**3584 / (q**128 * y[0] ** 2)
        h = (
            sum(abs(x) * L[2 * j] ** 0.5 / y[0] for j, x in enumerate(c))
            * (10 / q**4) ** 0.5
        )
        good.append((m, h, y[0], v, c))
    best = 0
    for k in range(1, len(good) + 1):
        f = good[:k]
        r = sum(h / m for m, h, *_ in f) / (1 + sum(h * h / m for m, h, *_ in f))
        if max(r * h for m, h, *_ in f) >= 1:
            continue
        b = [round((1 - r * h) * 2**32 / m) for m, h, *_ in f]
        g = 0
        for z, (_, _, u, v, c) in zip(b, f):
            assert z >= 0
            g += F(z * z * v, u * u)
        p = [
            sum(F(z * a[4][j], a[2]) for z, a in zip(b, f) if j < len(a[4]))
            for j in range(max(len(a[4]) for a in f))
        ]
        W = sum(
            abs(a) * abs(c) * L[i + j] for i, a in enumerate(p) for j, c in enumerate(p)
        )
        cost = (g * F(2**3584, q**128) + W * F(10, q**4)) / sum(b) ** 2
        best = max(best, (cost.denominator // cost.numerator).bit_length() - 1)
    return best


def checks():
    assert 8 + factorial(8) * 15**8 // q < 8**7
    assert 4 * 257 ** (9 * 256) < 2 ** (9 * 16 * 3 - 416) * 256 ** (9 * 256)
    for r in range(12):
        c = [
            j
            for j in range(256)
            if 1024 * r <= 48 * j
            and 48 * j + (16 if r == 6 else 48) <= 1024 * (r + 1)
            and j not in range(128, 141)
        ]
        assert len(c) >= 9
        for j in c[:9]:
            assert any((256 * b + j - 16768) % 11 == 0 for b in range(66, 77))
    costs = [cost(i) for i in range(8)]
    print(costs)
    assert max(costs) <= 862
    for t, want in (
        (6500, 12),
        (7000, 19),
        (7500, 25),
        (8000, 29),
        (8500, 33),
        (9000, 36),
        (10000, 41),
        (11000, 45),
        (12000, 49),
    ):
        bits = [fit(t, w) for w in (457, 782, 862)]
        print(t, bits)
        assert min(bits) >= want


if __name__ == "__main__":
    checks()

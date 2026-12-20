from cmath import exp
from fractions import Fraction as F
from math import cos, pi, prod, sin, sqrt
from random import Random

import five

rng = Random(10509)


def arithmetic():
    for n in [1, 2, 3, 7, 16, 31, 100]:
        a = [rng.randrange(1 << 85) for _ in range(n)]
        b = [rng.randrange(1 << 25) for _ in range(n)]
        out = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        assert five.convolution(a, b) == out
        size = five.M
        five.M = n
        corr = five.correlation(a, b)
        five.M = size
        assert corr == [sum(a[i] * b[(i + j) % n] for i in range(n)) for j in range(n)]
    print("packed products and cyclic correlations match direct counts")


def displacements():
    q = five.q
    for x in [1, q - 1, q // 2, *[rng.randrange(1, q) for _ in range(100000)]]:
        r = 99 * x % q
        z = ((x + 99 * x // q) << 32) + (r + 99 * r // q)
        assert z == (x << 64) // q
        for j in range(8):
            assert ((z >> (64 - 18 - 4 * j)) % (1 << 18)) == five.M * (
                (x << (4 * j)) % q
            ) // q
    for q, s in [(5, 2), (13, 5), (17, 4), (29, 12), (97, 22), (257, 16)]:
        assert s * s % q == q - 1
        full = set()
        for x in range(1, q // 2 + 1):
            y = x * s % q
            if y <= q // 2:
                orbit = {x, y, q - x, q - y}
                assert len(orbit) == 4 and not orbit.intersection(full)
                full.update(orbit)
        assert full == set(range(1, q))
    print("800024 field cells and six complete small orbit partitions agree")


def digit_bounds():
    lo, _ = five.power_table(36 * five.D)
    levels = five.levels(lo)
    for i, j in enumerate(levels):
        upper = (1 - 1 / five.D) ** (8 * j)
        for fraction in (0, 0.37, 1):
            x = (i + fraction) / five.M
            actual = prod(abs(cos(pi * k * x)) for k in (1, 2, 4, 8))
            assert actual <= upper + 1e-12
    cosine, sine = five.circles()
    for i, (a, b) in enumerate(zip(cosine, sine)):
        assert abs(a / five.B - cos(2 * pi * i / five.P)) < 2 / five.B
        assert abs(b / five.B - sin(2 * pi * i / five.P)) < 2 / five.B
    print("digit and trigonometric tables pass direct sample checks")


def pair_restriction():
    q, s = 13, 5
    for _ in range(40):
        f = {
            (i, j): exp(2j * pi * rng.random()) * rng.random()
            for i in range(q)
            for j in range(q)
        }
        g = {k: v * max(0, 1 - 0.45 / abs(v)) for k, v in f.items()}

        def energy(coeffs):
            return (
                sum(
                    abs(
                        sum(
                            v * exp(2j * pi * x * (i + s * j) / q)
                            for (i, j), v in coeffs.items()
                        )
                    )
                    ** 2
                    for x in range(q)
                )
                / q
            )

        pairs = [
            ((i, j), ((i + d) % q, (j + s * d) % q)) for i, j in f for d in range(1, q)
        ]
        full = energy(f)
        diagonal = sum(abs(v) ** 2 for v in f.values())
        assert (
            abs(full - diagonal - sum(f[i] * f[j].conjugate() for i, j in pairs)) < 1e-9
        )
        residual = {k: v - g[k] for k, v in f.items()}
        estimate = full - diagonal + sum(abs(v) ** 2 for v in residual.values())
        estimate += 2 * sum(abs(g[i] * f[j]) for i, j in pairs)
        assert energy(residual) <= estimate + 1e-9
    print("40 direct projected products match the off-diagonal decomposition")


def geometry():
    for k in range(10001):
        z = k / 10000
        r = min(0.6, z / (1 + sqrt(1 - z * z)))
        assert (1 - r * z) / (1 - r * r) <= 1.125 - z * z / 2 + 1e-15
    for _ in range(1000):
        u = [rng.randrange(-16, 17) for _ in range(4)]
        normalized = sum(x * x for x in u)
        v = u[::-1]
        p = [rng.randrange(-16, 17) for _ in range(4)]
        r = [rng.randrange(-16, 17) for _ in range(4)]

        def dot(a, b, normalized=normalized):
            return F(sum(x * y for x, y in zip(a, b)), normalized)

        def loss(a, b):
            return dot(a, a) - 2 * dot(a, b) + dot(b, b)

        assert dot(u, v) ** 2 <= F(1, 4) + loss(u, p) + loss(v, r) + F(6, 5) * abs(
            dot(p, r)
        )
    print("geometry passes 10001 scalar checks and 1000 rational examples")


if __name__ == "__main__":
    arithmetic()
    displacements()
    digit_bounds()
    pair_restriction()
    geometry()

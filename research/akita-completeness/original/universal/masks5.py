import random
import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "l3"))
from certificate import P, cos_range
from earlier import G, abs_hat, certify_tables

assert __debug__
L = 10**12
g = Q(99348, 100000)
f = [
    ((i + 8) % 16 - 8) ** 2 + (((i + 8) // 16 + 8) % 16 - 8) ** 2 - 43
    for i in range(256)
]
A = [ceil(abs_hat(f, i) * L) for i in range(7)]
B = [ceil(abs_hat([x * x for x in f], i) * L) for i in range(7)]
assert all(
    sum(cos_range(2 * k * (2 * i - 15))[0] for i in range(16)) >= 16 * P * g ** (k * k)
    for k in range(1, 5)
)
assert all(abs_hat([1] * 16, k) <= G ** (k * k) for k in range(1, 13))


def sample(s):
    r = s.getrandbits(129)
    x = r >> 31
    y = [0] * 128
    n = 127
    for k in reversed(range(1, 32)):
        while comb(n, k) > x:
            n -= 1
        y[n] = 1 - 2 * ((r >> (k - 1)) & 1)
        x -= comb(n, k)
        n -= 1
    assert not x
    return y


def basis(row):
    u = [0] * 128
    for i, v in enumerate(row):
        j = i // 16 % 4
        a = i % 16 * 4
        if j == 0:
            u[a + i // 64 * 64] += v
        elif i < 64:
            u[a + j] += v
            u[a + 68 - j] += v
        else:
            u[a + 64 + j] += v
            u[a + 4 - j] -= v
    return u


def vector(masks, i):
    a = b = c = d = 0
    for x in masks:
        u = basis([x[i - j] if j <= i else -x[i - j] for j in range(128)])
        for h in u:
            a = 2 * a + (h == 1)
            b = 2 * b + (h == -1)
            c = 2 * c + (h == 2)
            d = 2 * d + (h == -2)
    return (a, b, c, d, (a | b).bit_count() + 4 * (c | d).bit_count())


@cache
def hi(n):
    return ceil(G**n * L) if n < 4350 else 1


@cache
def lo(n):
    return int(g**n * L)


assert G**4350 * L < 1


def calc(masks):
    vec = [vector(masks, i) for i in range(128)]
    m = v = 0
    nm = 999
    for i, (a, b, c, d, e) in enumerate(vec):
        w = 1 + (i % 4 != 0)
        m += w * (
            2 * sum(A[k] * hi(k * k * e) for k in range(1, 7))
            + 112 * L * hi(49 * (a | b).bit_count())
        )
        v += (
            w
            * w
            * (
                B[0] * L
                + 2 * sum(B[k] * hi(k * k * e) for k in range(1, 7))
                + 8460 * L * hi(49 * (a | b).bit_count())
            )
            * L
        )
        for j in range(i):
            h, l, p, q, r = vec[j]
            ww = 2 * w * (1 + (j % 4 != 0))
            u = ((a | b) & ~(h | l | p | q)).bit_count()
            t = ((h | l) & ~(a | b | c | d)).bit_count()
            nm = min(nm, u, t)

            def dot(a, b, h, l):
                return ((a & h) | (b & l)).bit_count() - ((a & l) | (b & h)).bit_count()

            s = (
                dot(a, b, h, l)
                + 2 * (dot(c, d, h, l) + dot(a, b, p, q))
                + 4 * dot(c, d, p, q)
            )
            f = e + r
            y = (
                sum(max(hi(f + k) - lo(f), hi(f) - lo(f + k)) for k in [2 * s, -2 * s])
                * 2
                * A[1]
                * A[1]
            )
            for k in range(1, 7):
                for z in range(1, 7):
                    if k == z == 1:
                        continue
                    m0 = k * k * u + z * z * t
                    power = k * k * e + z * z * r
                    scaling = max((k + z) ** 2, 16)
                    y += (
                        2
                        * A[k]
                        * A[z]
                        * (
                            hi(max(m0, (power + 2 * k * z * s) * 16 // scaling))
                            + hi(max(m0, (power - 2 * k * z * s) * 16 // scaling))
                            + 2 * hi(power)
                        )
                    )
            y += 2 * 112**2 * L**2 * (hi(49 * u) + hi(49 * t))
            v += ww * y
    return 9632 + ceil(Q(m, L**2)), ceil(Q(v, L**3)), nm


if __name__ == "__main__":
    certify_tables()
    s = random.Random(17)
    for _ in range(4):
        masks = [sample(s) for _ in range(5)]
        m, v, n = calc(masks)
        print(m, v, n, flush=True)
        assert m <= 10700 and v <= 550000

from fractions import Fraction as F
from functools import cache
from math import comb, prod
from singlelow import bias, collision, Q, ceiling

COS = (1000, 924, 708, 383, 0, 383, 708, 924)
DENSITY = F(2**32, Q) ** 512


@cache
def profiles(h, q):
    lo = [sum(F(x, 1000) ** i for x in COS[:: 8 // q]) / q for i in range(h + 1)]
    top = [
        max(
            sum(F(COS[((a + j * b) % q) * (8 // q)], 1000) ** i for j in range(4)) / 4
            for a in range(q)
            for b in range(1, q)
        )
        for i in range(h + 1)
    ]
    assert all(x <= y <= 1 for x, y in zip(lo, top))
    return lo, top, [F(1)] * (h + 1)


@cache
def tilted(h, q, r):
    t = F(r, 100)
    polys = profiles(h, q)
    f = [sum(comb(h, j) * p[j] * t**j for j in range(h + 1)) for p in polys]
    bounds = []
    for i in range(h):
        z = F(1)
        for a in range(i + 1):
            for p in polys:
                x = sum(
                    comb(h - i - 1, j) * p[a + j + 1] * t ** (j + 1)
                    for j in range(h - i)
                )
                y = sum(comb(h - i, j) * p[a + j] * t**j for j in range(h - i + 1))
                z = min(z, x * (y - x) / (y * y))
        bounds.append((z * 1000) // 1)
    return f, bounds


@cache
def integral(n, z):
    assert 0 <= 4 * z <= 1000
    m = n // 2
    return F(
        sum(
            comb(m, 2 * j)
            * comb(2 * j, j)
            * z ** (2 * j)
            * (1000 - 2 * z) ** (m - 2 * j)
            for j in range(m // 2 + 1)
        ),
        1000**m,
    )


def one_layer(h, q, n, k):
    if n < 23:
        return F(1)

    def estimate(r):
        f, bounds = tilted(h, q, r)
        return (
            f[0] ** (n - 23)
            * f[1] ** 16
            * f[2] ** 7
            * prod(integral(n, v) for v in bounds)
            / (F(r, 100) ** k * comb(n, k)) ** h
        )

    return min(
        F(1), *(estimate(r) for r in (20, 28, 34, 38, 40, 42, 43, 44, 46, 48, 50, 54))
    )


@cache
def improve(h):
    if h < 0:
        return F()
    n = 2**98
    totals = [F(0)] * 3
    for k in range(31, 0, -1):
        if not n:
            break
        m = max(i for i in range(k, 129) if comb(i, k) <= n)
        weight = F(comb(m, k), 2**98)
        n -= comb(m, k)
        for d in range(3):
            totals[d] += weight * ceiling(one_layer(h, 2 ** (d + 1), m, k))
    assert n == 0
    assert h >= 2
    return min(bias(h), ceiling(DENSITY * max(*totals, collision(121))))


def controls():
    from math import log2
    from verify import cos_bound, GRID

    for t, x in enumerate(COS):
        assert 1000 * max(map(abs, cos_bound(32 * t))) <= x * GRID
    for q in [2, 4, 8]:
        for h in [3, 4, 5, 6, 7, 8]:
            y = profiles(h, q)
            assert len(y[0]) == h + 1
    for h in (3, 4, 5, 6, 7, 8):
        val = improve(h)
        print(
            h,
            "bias before, after in bits",
            round(-log2(float(bias(h))), 6),
            round(-log2(float(val)), 6),
            val,
            flush=True,
        )


if __name__ == "__main__":
    controls()

from functools import cache
from fractions import Fraction as F
from math import comb, ceil
from gains import layers, bounds, R, S, Q


@cache
def coefs(u, v, p, a, b, t):
    poly = [F(1)] + [F(0)] * t
    for x, y in [(u, 0)] * a + [(v, p)] * b:
        poly = [c + x * d + y * e for c, d, e in zip(poly, [0] + poly, [0, 0] + poly)]
    return poly[t]


def up(x, factor=10**12):
    return F(ceil(factor * x), factor)


def B(odd):
    rho = F(853554, 10**6) if odd else F(1, 2)
    assert all(
        F(1, 2) + F(max(map(abs, bounds(64 * k * d))), 2 * R) <= rho
        for d in range(1, 16, 2)
        for k in ((1, 3, 5, 7) if odd else (2, 6))
    )
    t = F(1, 2) if odd else F(1)
    u = (1 + rho) / 2
    p = (1 + 2 * rho**2 + t) / 4
    v = (3 + 4 * rho + t) / 4
    if odd:
        assert p <= u**2 and v <= 2 * u
    else:
        assert p >= u**2 and v == 2 * u
    m = 0
    for n, k, w in layers():
        b = max(0, n - 80) if odd else min(48, n // 2)
        if n < 100:
            m += w
        else:
            m += coefs(u, v, p, n - 2 * b, b, k)
    full = coefs(u, v, p, 32, 48, 31)
    print(
        "kernel odd",
        odd,
        "u,v,p,layer,flat",
        *[float(x) for x in (u, v, p, m / S, full / S)],
    )
    return up(min(m, full) / S)


@cache
def pair(N, b):
    if N == 1:
        return F(1)
    return up(
        min([F(1)] + [F(s + 1, 2 * N) + F(N - 1, 2 * s) * b for s in range(1, N)])
    )


def classes(B1, B2, k):
    stats = [F(0)] * 3
    chosen = {(128 + 8 * k - g) % 128 for g in range(9)}
    forced = set()
    for n, c, weight in layers():
        t = sum(i < n for i in chosen)
        f = len(forced & chosen)
        for j in range(t + 1):
            if j > c or t - j > n - c:
                continue
            mult = comb(t, j) * comb(n - t, c - j)
            if not mult:
                continue
            M = 2 ** (f + j)
            N = comb(t, j)
            stats[0] += mult * pair(M, B1)
            stats[1] += mult * min(pair(M, B2), pair(M * N, B1))
            stats[2] += mult * pair(N, B2)
        forced.add(n)
    return [up(F(2**32, Q) ** 256 * s / S) for s in stats]


def main():
    B1 = B(True)
    B2 = B(False)
    assert B2 < B1
    rows = []
    for s in range(16):
        chars = classes(B1, B2, s)
        val = F(43, 2)
        for k in range(1, 9):
            f = F(
                max(
                    abs(x)
                    for x in map(
                        sum,
                        zip(
                            *(
                                tuple(c * v * v for c in bounds(32 * k * v))
                                for v in range(-8, 8)
                            )
                        ),
                    )
                ),
                16 * R,
            ) * (1 if k == 8 else 2)
            val += f * (
                chars[0] if k % 2 else chars[1] if k % 4 else chars[2] if k % 8 else 1
            )
        top = ceil(val * 224 + F(14336, 2**12000))
        print(s, *[float(x) for x in chars], float(val), top, 14336 - top)
        rows.append(14336 - top)
    print("mean gain", sum(rows) / 16)
    return rows


if __name__ == "__main__":
    main()

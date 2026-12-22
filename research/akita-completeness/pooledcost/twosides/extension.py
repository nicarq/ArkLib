from bit_gain import *
from math import isqrt
from functools import cache
from fractions import Fraction as F


@cache
def window(odd, width):
    if width == 8:
        return B(odd)
    if width <= 0:
        return F(1)
    rho = F(853554, 10**6) if odd else F(1, 2)
    t = F(1, 2) if odd else F(1)
    u = (1 + rho) / 2
    p = (1 + 2 * rho**2 + t) / 4
    v = (3 + 4 * rho + t) / 4
    c0 = 4 * width
    c1 = 12 * max(0, width - 4)
    count = c0 + 2 * c1

    def cost(n, k):
        size = max(0, count - (128 - n))
        b = max(0, size - (c0 + c1)) if odd else min(c1, size // 2)
        return sum(
            coefs(u, v, p, size - 2 * b, b, j) * comb(n - size, k - j)
            for j in range(min(size, k) + 1)
        )

    s = sum(w if n < 115 else cost(n, k) for n, k, w in layers())
    return up(s / S)


@cache
def orbit(N, c):
    x = isqrt((N * c).numerator // (N * c).denominator)
    return up(
        min(
            [F(1)]
            + [F(s + 1, 2 * N) + c / (2 * s) for s in range(max(1, x - 1), x + 3)]
        )
    )


@cache
def row(odd, i, a, b):
    if b < a:
        return row(odd, i, b, a)
    l = [(0, 1)] + [(d, 2**j) for j, d in enumerate(a)]
    r = [(0, 1)] + [(d, 2**j) for j, d in enumerate(b)]
    n = 2 ** (i + len(a) + len(b))
    c = sum(p * q * 2**i * window(odd, 8 - d - e) for d, p in l for e, q in r) - window(
        odd, 8
    )
    return orbit(n, c)


@cache
def improve(odd, i, a, b):
    if b < a:
        return improve(odd, i, b, a)
    z = row(odd, i, a, b)
    if a:
        z = min(z, improve(odd, i, a[:-1], b))
    if b:
        z = min(z, improve(odd, i, a, b[:-1]))
    return z


def newclasses(B1, B2, k, d):
    stats = [F(0)] * 3
    interior = {(128 + 8 * k - g) % 128 for g in range(9)}
    outer = [
        (128 + 8 * k - g) % 128
        for g in list(range(-1, -d - 1, -1)) + list(range(9, 9 + d))
    ]
    assert len(set(outer) | interior) == 9 + 2 * d
    forced = set()
    for n, c, weight in layers():
        t = sum(i < n for i in interior)
        f = len(forced & interior)
        free = [j for j, z in enumerate(outer) if z < n]
        fixed = {j for j, z in enumerate(outer) if z in forced}
        total = 0
        for j in range(t + 1):
            if j > c or t - j > n - c:
                continue
            mult = comb(t, j) * comb(n - t, c - j)
            if not mult:
                continue
            m = 2 ** (f + j)
            N = comb(t, j)
            stats[2] += mult * pair(N, B2)
            t2 = min(pair(m, B2), pair(m * N, B1))
            if n < 115:
                stats[0] += mult * pair(m, B1)
                stats[1] += mult * t2
                total += mult
                continue
            for v in range(1 << len(free)):
                x = v.bit_count()
                if x > c - j or n - t - len(free) < c - j - x:
                    continue
                w = comb(t, j) * comb(n - t - len(free), c - j - x)
                total += w
                used = fixed | {u for i, u in enumerate(free) if v >> i & 1}
                a = tuple(h + 1 for h in range(d) if h in used)
                b = tuple(h + 1 for h in range(d) if h + d in used)
                stats[0] += w * improve(True, f + j, a, b)
                stats[1] += w * min(t2, improve(False, f + j, a, b))
        assert total == weight
        forced.add(n)
    return [up(F(2**32, Q) ** 256 * s / S) for s in stats]


def run(d=3):
    B1 = window(True, 8)
    B2 = window(False, 8)
    for s in range(max(0, 8 - 2 * d), 9):
        print(
            "width, kernels",
            s,
            float(window(True, s)),
            float(window(False, s)),
            flush=True,
        )
    rows = []
    for s in range(16):
        chars = newclasses(B1, B2, s, d)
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
        print(s, *[float(x) for x in chars], float(val), top, 14336 - top, flush=True)
        rows.append(14336 - top)
    print("mean gain", sum(rows) / 16)
    return rows


if __name__ == "__main__":
    run()

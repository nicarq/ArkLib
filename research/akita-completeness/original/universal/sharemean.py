from functools import cache
from math import ceil, isqrt

from projectedmean import (
    F,
    P,
    cos_range,
    packing,
    polynomial_log,
    root,
    sigma,
    sin_range,
    size,
    up,
)

assert __debug__
trace = F(".0851")


def diagonal():
    A = F("3.5") * F(5, 8) * (4 * F(5, 8) + F("1.05") + 4 + F(".53") * 272 / 512)
    A /= 10**6 * (6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2)
    m = [1] * 16 + [2] * 48 + [1] * 16
    p = packing()
    g0 = [
        -A * sum(x * cos_range(4 * (i - j))[0] for j, x in enumerate(m)) / (2 * P)
        for i in range(128)
    ]
    g = [ceil(size * sum(s * g0[j] for j, s in ev)) for ev in p]
    LP = [
        [
            4
            * sum(
                z * (g[i + j] if i + j < 128 else -g[i + j - 128]) for i, z in entries
            )
            for entries in p
        ]
        for j in range(128)
    ]
    levels = []
    for r in range(1, 128, 2):

        def columns(trig, r=r):
            weights = [
                sum(trig(4 * r * (8 * k + i))[0] for k in range(16)) for i in range(8)
            ]
            return [
                [sum(row[16 * i + b] * x for i, x in enumerate(weights)) for row in LP]
                for b in range(16)
            ]

        groups = list(zip(columns(cos_range), columns(sin_range), strict=True))
        vals = []
        for u, v in groups:
            row = 0
            for x, y in groups:
                c = sum(a * b + h * k for a, h, b, k in zip(u, v, x, y, strict=True))
                s = sum(a * k - h * b for a, h, b, k in zip(u, v, x, y, strict=True))
                row += isqrt(c * c + s * s) + 1
            vals.append(F(row, (size * P) ** 2) + F(1, 10**7))
        levels.append(vals)
        assert max(vals) < 3
    z = F(2 * P**2, 128**2 * sin_range(2)[0] ** 2)
    H = F(0)
    for v in zip(*levels, strict=True):
        assert v[0] >= max(v[1:])
        H += z * v[0] + (1 - z) * max(v[1:])
    H /= 16
    assert F("1.697") > H
    amount = sum(
        F((21 + int(j % 3 == 2)) ** 2) / (sigma if j == 6 else 1) for j in range(12)
    )
    assert amount == 6003
    assert F(".2625") * 2048 * 1067 * amount * H / (1024 * 256) ** 2 < trace
    return H


@cache
def share(t, n, v):
    assert t > 0 and 0 <= n <= 65 and 0 < v <= 1
    T = trace * F(16 * n + 27, 1067)
    N = F(".345") + T
    E = F(".286")
    B = E + N + 2 * root(E * N)
    opts = []
    for j in range(5, 61, 2):
        f = F(j, 100)
        if t * F(".0162") >= 1 - f:
            continue
        K = t / (1 - f - F(".0162") * t)
        d = 2 * K * T * (1 - f) * v / (1 - f * v)
        if d >= 1:
            continue
        inc = (1 - f) * K * (F(".17") + B / (1 - d))
        y = t / (f * (1 - sigma))
        for k in range(67, 99, 2):
            h = F(k, 100)
            z = F(ceil(4 * y / h), 4)
            if z > 25:
                continue
            opts.append(inc + f * (polynomial_log(z) + y * F(".05") ** 2 / (1 - h)))
    assert opts
    return up(min(opts))


if __name__ == "__main__":
    print(float(diagonal()))
    for n in [20, 65]:
        print(n, [float(share(F(t, 4), n, F(".65"))) for t in range(6, 13)])

from math import ceil

from nmom import D, P, coeff
from nquart import cache, caps, choices, probs
from nswap import groups


def num(t, s, l, x, n):
    m, rem = divmod(s, 2 * (x - l))
    y = l + (rem + 1) // 2
    R = t - 2 * (m + 1) * l
    a, b, c = 2 * (x + y + l), 4 * (x * y + x * l + y * l), 8 * x * y * l
    p = 2 * m * x + 2 * y + R
    q = -4 * (m * x * (y + l) + y * (x + l)) - 2 * R * (x + y)
    r = 8 * x * y * l * (m + 1) + 4 * R * x * y
    z = 0.2625 / (n * n)
    u, v, w = 1, 0, 0
    best = 1
    idx = 1
    for i in range(200):
        h = (
            (a * i + p) * u
            + i * (q - b * (i - 1)) * v * z
            + i * (i - 1) * (r + c * (i - 2)) * w * z * z
        ) * z
        w, v, u = v, u, h
        if h < best:
            best = h
            idx = i + 1
        if h > 4 * best:
            break
    u, v, w = 1, 0, 0
    for i in range(idx):
        h = (
            (a * i + p) * u
            + i * (q - b * (i - 1)) * v
            + i * (i - 1) * (r + c * (i - 2)) * w
        )
        w, v, u = v, u, h
    return D(u * coeff(idx) * 21**idx * (idx - 1) ** (idx - 1) * n**2) / (
        (80 * n * n) ** idx * P * idx**idx
    )


@cache
def mass(n, k, b, j):
    coef = choices(sum(k[-2:]) - 2)[j][1]

    @cache
    def point(i):
        val = caps(k, b, n, j, i)
        return D(0) if val is None else min(D(1008000000), coef * num(*val, n))

    cap = D(1008000000) / 2**162

    def check(lo, hi):
        nonlocal cap
        z = point(hi) * probs(lo) / 2**256
        if z <= cap:
            return
        if hi <= lo + 1:
            cap = z
            return
        q = (lo + hi) // 2
        check(lo, q)
        check(q, hi)

    check(-21, 648)
    point.cache_clear()
    return D("1.04") * cap


B = (4, 9, 16, 22, 27, 32, 37, 42, 47, 52, 56, 58, 64)


def bins():
    for n in range(9000, 32001, 500):
        x = [
            [ceil(2**160 * min(mass(n, k, b, j) for j in (1, 2, 3))) for b in B]
            for k in groups
        ]
        yield n, x
        caps.cache_clear()


if __name__ == "__main__":
    for n, x in bins():
        print(n, x, flush=True)

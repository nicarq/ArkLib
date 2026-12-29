from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, isqrt

assert __debug__
C = F("5.25") / 7727150 * F(5, 8) ** 2
N = 112


def sqrt(x):
    return F(isqrt(x * 10**16 // 1) + 1, 10**8)


@cache
def ex(x):
    assert 0 <= x <= 75
    a = b = 1
    for i in range(1, 180):
        a *= F(x, i)
        b += a
    return b + a


def layout():
    rows = [[t for t in range(66, 109) if t % 8 == j] for j in range(8)]
    masks = [sum(1 << (t % 11) for t in row) for row in rows]
    dep = []
    for s in range(1, 256):
        d = 0
        for j in range(8):
            if s >> j & 1:
                d ^= masks[j]
        if not d:
            dep.append(tuple(j for j in range(8) if s >> j & 1))
    assert set(dep) == {(0, 2, 4, 6), (0, 3, 4, 7), (2, 3, 6, 7)}
    for l in range(128):
        ks = []
        for row in rows:
            k = {(15808 + 128 * t + l) % 1024 for t in row}
            assert len(k) == 1 and 5 <= len(row) <= 6
            ks.append(k.pop())
        assert len(set(ks)) == 8 and len({(3 * k) % 128 for k in ks}) == 1
        for r in range(4):
            assert (ks[r] + 512) % 1024 == ks[r + 4]
            assert len({t % 11 for t in rows[r] + rows[r + 4]}) == len(
                rows[r] + rows[r + 4]
            )


def middleproxy(v, f, R, g, a):
    V = F(v, R**2)
    U = F(f, R**4)
    A = sqrt(V * U)
    assert V + A * a / 3 + 2 * U * ex(a) / a**2 <= g
    assert (
        (1 + V * a * a / 2 + A * a**3 / 6)
        / sum(F(a**j, factorial(j)) for j in range(40))
        + U
    ) * ex(1 / (2 * g)) <= 1
    return g * R**2


@cache
def convolve(v, f, R):
    m = [1, 0, v, isqrt(v * f) + 1] + [f * R ** (i - 4) for i in range(4, 4 * N + 1)]
    h = [0] + [isqrt(m[2 * i]) + 1 for i in range(1, 2 * N + 1)]
    return tuple(
        tuple(
            sum(comb(2 * i, l) * x[l] * y[2 * i - l] for l in range(2 * i + 1))
            for i in range(1, N + 1)
        )
        for x, y in ((m, m), (m, h), (h, h))
    )


def price(K, v=2890, f=57750000, R=886, g=57, r=10, a=80, b=440, c=80):
    a, b, c = (F(t, 1000) for t in (a, b, c))
    H = (
        sqrt(F(85 * 112 * K, 2 * 65536))
        + sqrt(middleproxy(v, f, R, F(g, 1000), r)) / 16
        + sqrt(2464) / 256
    ) ** 2
    x = 1
    z = 0
    for w, s in sorted([(a, 3696), (c, 4 * H)]):
        y = x - 4 * C * s / w
        assert y > 0
        z += 512 * w * (x - y) / y
        x = y
    q = 4 / (b * x)
    assert 2 * q * C * (2 * R) ** 2 < 75
    assert ex(2 * q * C * (2 * R) ** 2) / 2 ** (N + 1) < F(1, 10**12)
    h = [
        F(1, 10**12)
        + sum(
            F(t * factorial(i), factorial(2 * i)) * (4 * q * C) ** i
            for i, t in enumerate(p, 1)
        )
        for p in convolve(v, f, R)
    ]
    return [
        ceil(t * 1000) / 1000
        for t in (z + 128 * b * h[0], 256 * b * h[1], 128 * b * h[2])
    ]


if __name__ == "__main__":
    layout()
    for k in (1000, 5766):
        for m in ((), (4000, 100000000, 935, 62, 9), (5500, 200000000, 1000, 64, 9)):
            print(k, m, price(k, *m), price(k, *m, b=390))

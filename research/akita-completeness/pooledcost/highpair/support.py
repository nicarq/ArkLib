from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt

from digits import spectrum

Q = (1 << 32) - 99
D = 1 << 55


def up(n, d):
    return -(-n // d)


def root(n, k=2, grid=1):
    n = ceil(n * grid**k)
    if k == 2:
        return F(isqrt(n - 1) + 1 if n else 0, grid)
    m = 1 << ((n.bit_length() + k - 1) // k)
    x = 0
    while m > x + 1:
        y = (m + x) // 2
        if y**k >= n:
            m = y
        else:
            x = y
    assert (m - 1) ** k < n <= m**k
    return F(m, grid)


def rs(x):
    return root(x, 2, 10**5)


def r4(x):
    return root(x, 4, 1000)


@cache
def cos(i):
    j = i % 512
    if j % 128 == 0:
        v = (D, 0, -D, 0)[j // 128]
        return v, v
    a, b = spectrum.cos(j)
    return a * D // spectrum.GRID, up(b * D, spectrum.GRID)


def ipow(x, n, upward):
    def mul(x, y):
        return up(x * y, D) if upward else x * y // D

    a = D
    while n:
        if n % 2:
            a = mul(a, x)
        n //= 2
        x = mul(x, x)
    return a


def moment(y, step=16, start=512):
    co = []
    for k in range(129):
        a, b = map(
            sum,
            zip(
                *[
                    (lo * y[z], hi * y[z])
                    for z in range(256)
                    for lo, hi in [cos(2 * z * k)]
                ]
            ),
        )
        t = 1 if k in (0, 128) else 2
        if k <= 16 and b <= 0:
            lo = max(0, cos(2 * k * 4)[0])
            assert all(
                ipow(lo, i * i, False) <= ipow(max(0, cos(2 * k * i)[0]), 16, True)
                for i in range(1, 5)
            )
            co.append((t * b, lo, False))
        else:
            best = max(max(map(abs, cos(2 * k * i))) for i in range(1, 5))
            if k not in (0, 128):

                def test(r, k=k):
                    return all(
                        ipow(r, i * i, False) >= max(map(abs, cos(2 * k * i)))
                        for i in range(1, 5)
                    )

                lo = 0
                hi = D
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if test(mid):
                        hi = mid
                    else:
                        lo = mid
                best = hi
            co.append((t * max(abs(a), abs(b)), best, True))
    grid = range(start, 54561, step)
    worst = max(
        (
            sum(
                w * ipow(t, l if pos else up(l + step - 1, 16), pos) for w, t, pos in co
            ),
            l,
        )
        for l in grid
    )
    return F(worst[0], 256 * D * D), worst[1]


def kind(i):
    if i < 12288:
        return "LMH"[(i // 16) % 3]
    if i < 15808:
        return "E"
    if i < 29760:
        return "T"
    j = i - 29696
    return "B" if 432 <= j < 752 or 768 <= j < 832 else "Z" if j >= 840 else "F"

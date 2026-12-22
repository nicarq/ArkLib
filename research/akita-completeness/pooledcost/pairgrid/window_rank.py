from fractions import Fraction as F
from functools import cache
from math import ceil, log2

from rowbounds import Q, upper_root

PROFILES = {
    (5, 28, 6): -15,
    (7, 20, 5): -14,
    (8, 16, 4): -27,
    (9, 12, 3): -34,
    (10, 8, 2): -32,
}
CAPS = (500, 1000, 1500, 2000, 2500, 3000, 3500, 4000, 4500, 4861, 5250, 5500, 5880)
OBSERVATIONS = {
    6: 2047 + 7 * 255,
    7: 255 + 2 * 255 + 8 * 256,
    8: 638 + 8 * 256,
    9: 638 + 8 * 256,
}


def slots(b, length, masks):
    labels = {}
    for j in range(256 - length + 1):
        if 3 * j < 64 * b or 3 * (j + length - 1) >= 64 * (b + 1):
            continue
        rows = []
        for r in range(65, 109):
            start = 256 * r + j - 16768
            if start // 11 == (start + length - 1) // 11:
                assert 0 <= start // 11 < 1024
                rows.append(start // 11)
        assert len(set(rows)) == len(rows) == masks
        labels[j] = set(rows)
    return labels


def layout():
    assert Q == 2**32 - 99
    assert (8**4 + 4**4) * 25 == 17 * 80**2
    assert F(2**32, Q) ** 2048 < 2
    suffix = 11 * (256 + 2048)
    unit = 11 * 256
    for b, cost in OBSERVATIONS.items():
        low = 2048 * (64 * b // 3 - 128)
        high = 2048 * ((64 * b + 63) // 3 - 127)
        bands = [
            k
            for k in range(8)
            if low < suffix + (k + 1) * unit and suffix + k * unit < high
        ]
        assert bands == {6: list(range(7)), 7: [6, 7], 8: [], 9: []}[b]
        values = []
        for length, h, _ in PROFILES:
            starts = slots(b, length, h)
            values.append((min(starts), max(starts), h))
        print(
            "block, rank cost, first and last starts with active-mask counts",
            b,
            cost,
            values,
        )


def moment(n, c, t, fourth=F(17, 25)):
    d = ceil(c - fourth * F(c * c, n))
    a, b = 1, 0
    for u in range(2, t + 1):
        a, b = b, 2 * (u - 1) * (d * a + b)
    return F(b, c**t)


def lower(n, m, k, p):
    a = p
    b = n // k
    while b - a > 1:
        s = (a + b) // 2
        if 31.9999 * (s - p) + 4 * k * max(0, s - m) > k * s * log2(64 * k * s) / 2:
            b = s
        else:
            a = s
    return b


@cache
def loss(profile, p, k):
    return projection(profile, p, k, 2 * F(2) ** PROFILES[profile])


@cache
def projection(profile, p, k, spectral, norm=80, gap=9, fourth=F(17, 25)):
    length, h, j = profile
    n = 2048 * length
    assert k in (1, 2)
    m = 128 * h + 1
    s = lower(n, m, k, p)
    c = n - k * (s - 1) - 1
    assert p < s <= n // k and norm * c > gap * n
    assert Q ** (2 * (s - p)) * 16 ** (2 * k * max(0, s - m)) > (64 * k * s) ** (k * s)
    dilation = F(norm * c, norm * c - gap * n) ** (2 * j)
    a = dilation * moment(n, c, 2 * j, fourth)
    b = dilation * upper_root(spectral * moment(n, c, 4 * j, fourth))
    return s, c, a, b


def regular(cap):
    return (5, 28, 6) if cap <= 3000 else (7, 20, 5)


def linked(cap):
    if cap <= 2500:
        return (7, 20, 5)
    if cap <= 3500:
        return (8, 16, 4)
    if cap <= 4000:
        return (9, 12, 3)
    return (10, 8, 2)


def effective(cap):
    return min(cap, (cap + max(OBSERVATIONS.values())) // 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    layout()
    print(
        "width cap, components parameter k, projected cap, interval, order s, real dimension c, mean and spectral coefficients in 2^-80 units, joint exponent"
    )
    for cap in CAPS:
        for sign, limit in enumerate((cap, effective(cap)), 1):
            p = regular(limit) if sign == 1 else linked(limit)
            r, v, x, y = loss(p, limit, sign)
            bits = -ceil(log2(x + y))
            assert 2**bits * (x + y) <= 1
            print(cap, sign, limit, p[0], r, v, ceil(x * 2**80), ceil(y * 2**80), bits)

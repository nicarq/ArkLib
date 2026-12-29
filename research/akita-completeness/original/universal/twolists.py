from fractions import Fraction as Q
from functools import cache
from math import factorial

from coverprice import (
    ONE,
    TABLE,
    TWO,
    UNIT,
    C,
    cover,
    eta,
    log_upper,
    power,
    q,
    response,
    scale,
    soft,
    up,
)
from tiles import square_cdf

assert __debug__ and UNIT == 10**9
t = Q(23, 10)
m5, m4 = 5600, 2300
opening_tilt = t * (10 * m5 + 20 * m4) / 10**6
rho = Q(1001, 1000)
delta = 160
beta = 150
credit = 96


def slots(clip):
    a = {14, 15, 29, 11, 13, 25, 26, 27, 28}
    b = {6, 7, 8, 9, 0, 1, 2, 23, 24}
    if clip:
        a.add(10)
        b.add(3)
    out = [[], []]
    for z in range(64):
        ids = list(range((z - 30) % 64, 300, 64))
        k = 1 + (z >= 30 or clip and z < 10)
        gone = [[i for i in ids if i // 10 in choices] for choices in (a, b)]
        spare = [i for i in ids if i // 10 not in a | b]
        for d in gone:
            assert len(d) <= k
            while len(d) < k:
                d.append(spare.pop(0))
        for l in (0, 1):
            out[l].extend((i, 1 + (i in gone[1 - l])) for i in ids if i not in gone[l])
        assert len(ids) - k >= 3
    assert all(len(row) == (192 if clip else 202) for row in out)
    for row, omitted in zip(out, (a, b), strict=True):
        assert all(i // 10 not in omitted for i, v in row)
    assert all(sum(v for row in out for j, v in row if i == j) == 2 for i in range(300))
    return out


@cache
def digits():
    a = [1]
    for _ in range(40):
        b = [0] * (len(a) + 64)
        for i, v in enumerate(a):
            for j in range(-8, 8):
                b[i + j * j] += v
        a = b
    assert sum(a) == 1 << 160
    return a


def opening():
    a = digits()
    mode = a.index(max(a))
    mass = [0] * 641
    for i, v in enumerate(a):
        if v:
            s = 0 if i <= mode else (a[mode] ** 4 // v**4).bit_length() - 1
            mass[s] += v
    opts = cover()[1]
    assert [u for _, u in opts] == list(range(104, 288))
    assert all(x < cover()[0] for x, _ in opts)
    assert max(i for i, h in enumerate(mass) if h) < cover()[0] // 10000
    num = sum(v * power(i * opening_tilt) for i, v in enumerate(mass) if v)
    raw = 2 * factorial(10) * eta**40 * Q(num, ONE << 160) ** 8
    assert raw >= 1
    return Q(log_upper(raw.numerator, raw.denominator), scale)


@cache
def full(n):
    if not n:
        return [1]
    c = square_cdf(n)
    a = [0] * (1 + up(len(c) - 1, 50))
    for i, w in enumerate(c):
        a[up(i, 50)] += w - (c[i - 1] if i else 0)
    assert sum(a) == 1 << (512 * n) and min(a) >= 0
    return a


@cache
def convolution(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                c[i + j] += v * w
    return c


@cache
def profile(n, k, m1, m2):
    assert 0 <= m1 <= n - 2 * k and 0 <= m2 <= k
    a = full(n - 2 * k - m1)
    b = full(k - m2)
    h = [0] * (2 * len(b) - 1)
    h[::2] = b
    c = [0] * (credit * (m1 + 2 * m2)) + convolution(tuple(a), tuple(h))
    assert sum(c) == 1 << (512 * (n - k - m1 - m2))
    return tuple(c)


@cache
def limits(n, k):
    a = [0] * 288
    for i, v in enumerate(digits()):
        a[up(i * 28, 250)] += v

    def find(x, norm, d):
        total = 0
        for i in reversed(range(len(x))):
            total += x[i]
            if total * d > norm:
                return i
        raise AssertionError

    l, j = 0, 0
    for m1 in range(n - 2 * k + 1):
        for m2 in range(k + 1):
            p = profile(n, k, m1, m2)
            norm = sum(p)
            l = max(l, find(p, norm, 1 << delta))
            norm <<= 160
            j = max(
                j,
                find(
                    convolution(p, tuple(a)),
                    norm,
                    (24 * factorial(10) * eta**40) * (1 << delta),
                ),
            )
    assert j >= 104 + l
    return l, j


@cache
def major(w, clip, m):
    f = [response(1, w, j, clip) for j in range(m + 2)]
    assert f == sorted(f)
    lines = []
    for i in range(m + 1):
        lo, hi = max(0, i - 7), min(m, i + 7)
        b = up(f[hi + 1] - f[lo + 1], hi - lo)
        assert b >= 0
        lines.append((f[i + 1] - b * i, b))
    g = [max(a + b * i for a, b in lines) for i in range(m + 1)]
    assert all(g[i] >= f[i + 1] for i in range(m + 1))
    assert all(g[i - 1] + g[i + 1] >= 2 * g[i] for i in range(1, m))
    return g


@cache
def curve(n, k, w, h, clip):
    l, j = limits(n, k)
    y = up(h, 50)
    assert h % 50 == 0
    stop = y + (j if w == 60 else l)
    g = major(w, clip, stop)
    opts = cover()[1] if w == 60 else ((0, 0),)
    mu = m5 if n == 5 else m4
    prices = []
    for i in range(l + 1):
        v = max(10 * g[y + i + u] - mu * s for s, u in opts if i + u <= j)
        prices.append(power(t * v / (10 * UNIT)))
    best = 0
    for m1 in range(n - 2 * k + 1):
        for m2 in range(k + 1):
            a = profile(n, k, m1, m2)
            raw = sum(x * prices[i] for i, x in enumerate(a[: l + 1]))
            best = max(best, log_upper(raw, ONE * sum(a)))
    return Q(best, scale)


def score(h, clip):
    prices = [
        curve(n, k, w, h + extra, clip and w == 60 and n == 5)
        for n, k, w, extra in (
            (5, 1 + clip, 60, 0),
            (4, 1, 60, 250),
            (5, 2, 25, 250),
            (5, 2, 25, 0),
        )
    ]
    prior = 8 * sum(v * s for v, s in zip(prices, (10, 20, 4, 30), strict=True))
    log_op = opening()
    total = (log_op + prior + beta) / (t * 512) + Q(5, 100000)
    return total, prior, log_op, prices


def main():
    assert eta ** (202 * 128) < rho
    for table, k in ((C, 0), (TWO, 30), (TABLE, 110)):
        assert (
            max(v - soft[min(j + k, len(soft) - 1)] for j, v in enumerate(table))
            <= 50000
        )
    assert opening_tilt == Q(1173, 5000)
    for n, k in ((4, 1), (5, 1), (5, 2)):
        print(n, k, limits(n, k), flush=True)
    for clip in (False, True):
        slots(clip)
        h = 2200
        total, prior, op, prices = score(h, clip)
        assert total < Q(370, 1000)
        print(
            h,
            clip,
            total,
            float(total),
            float(prior),
            float(op),
            [float(v) for v in prices],
            flush=True,
        )

    def bit(n):
        return Q(1, 1 << n)

    common = 512 * bit(161) + 30 * Q(144 * 81**2, q**8)
    mode = rho * (2 * (bit(148) + bit(151) + (512 + 240) * bit(delta)) + bit(beta))
    low = bit(320) + 160 * rho * bit(154)
    assert common + mode < Q(72, 100000) * bit(136)
    assert common + 2 * mode + low < Q(203, 100000) * bit(136)
    print(
        "base loss",
        float((common + mode) * 2**136),
        "joint loss",
        float((common + 2 * mode + low) * 2**136),
    )


if __name__ == "__main__":
    main()

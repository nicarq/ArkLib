import itertools
from fractions import Fraction as F
from functools import cache
from math import ceil, factorial

assert __debug__
scale = 10**9
unit = 10**24
resolution = 128
radius = 120
plans = tuple(F(j, 20) for j in range(13, 51))
constant = F(".020")
linear = F(".048")
limit = F(".00104")


def error(c):
    return min(F(".00065"), limit / (1 + F(".283") * c) ** 2)


def uplog(x):
    assert unit <= x <= 2 * unit
    y = (x - unit) * unit // (x + unit)
    z = y
    v = 0
    for k in range(1, 48, 2):
        v += z // k
        z = z * y * y // (unit * unit)
    return 2 * v + 1000


@cache
def grid():
    assert 16**200 * unit < factorial(100) ** 2
    table = []
    log2 = uplog(2 * unit)
    for j in range(32 * resolution + 1):
        term = unit
        value = unit
        for k in range(1, 101):
            d = (2 * k * resolution) ** 2
            term = (term * j * j + d - 1) // d
            value += term
        value += term
        n = (value // unit).bit_length() - 1
        assert 0 <= n <= 50
        v = (value + (1 << n) - 1) >> n
        top = n * log2 + uplog(v) - unit * j // resolution
        table.append(-(-top * scale // unit))
    assert max(table) <= 1 and min(table) > -3 * scale
    return table


def lower(v):
    d = resolution * v
    table = grid()
    i = int(d)
    assert 19 <= v <= 24
    assert table[i + 1] - 3 >= -3 * scale
    return table[i + 1] - 3


def upper(table, u, w):
    i, r = divmod(resolution * u, w)
    return table[i] + (table[i + 1] - table[i]) * r // w + 1


def positive(y):
    assert 0 <= y <= 4
    term = F(1)
    s = term
    for k in range(1, 61):
        term *= y / k
        s += term
    return int(s * unit), ceil((s + term) * unit)


def fields(t, n):
    a, b = positive(t / 20)
    p = q = unit
    for _ in range(n):
        yield p + unit * unit // q, q + unit * unit // p + 1
        p = p * a // unit
        q = (q * b + unit - 1) // unit


def primitive(j):
    x = F(j, 20)
    y = -x * x / 2
    term = F(1)
    a = b = term
    for i in range(1, 121):
        term *= y / i
        a += term
        b += term / (2 * i + 1)
    assert term < F(1, 10**36)
    return x * b, a


@cache
def weights():
    data = [primitive(j) for j in range(radius + 1)]
    v = 2 * data[-1][0] - F(1, 10**32)
    assert v > 2 and data[-1][1] < F(1, 10**7)
    w = [F(0)] * (radius + 1)
    for j, ((u, a), (z, b)) in enumerate(itertools.pairwise(data)):
        w[j] += (j + 1) * (z - u) - 20 * (a - b)
        w[j + 1] += 20 * (a - b) - j * (z - u)
    w[0] *= 2
    out = [ceil(scale * (x + F(1, 10**30)) / v) for x in w]
    return out[:0:-1] + out


def pack(values):
    return int.from_bytes(b"".join(v.to_bytes(8, "little") for v in values), "little")


def trial(t, previous):
    c = t * t
    e = error(c)
    A = constant + linear * previous**4
    n = ceil(20 * 24 / t)
    step = t / 20
    d = step**2 * (F("1.26") + 126 * e) / 8 + F(1, 10**6)
    assert e * 123 * 24 * 24 / 2 > 3
    w = weights()
    assert min(w) >= 0 and sum(w) * 5 * scale < 2**64
    packed = pack(w)
    low, high = positive(c / 2)
    vals = list(fields(t, n + radius + 1))
    table = grid()
    margin = 10**20
    for N in (123, 126):
        a = F(N, 2) * e * step**2
        h = int((A - d + 1) * scale**2)
        k = int(a * scale**2)
        for i in range(250, 325, 5):
            p = F(i, 1000)
            ref = lower(N * p / (1 + p) ** 2)
            row = [
                scale
                - ref
                + upper(table, N * i * x * 2000 * low, (i * y + 2000 * high) ** 2)
                for x, y in vals
            ]
            assert min(row) > 0 and max(row) < 5 * scale
            result = pack(row[radius:0:-1] + row) * packed
            result >>= 128 * radius
            b = (result % (1 << (64 * (n + 1)))).to_bytes(8 * (n + 1), "little")
            margin = min(
                margin,
                min(
                    h + k * j * j - int.from_bytes(b[8 * j : 8 * j + 8], "little")
                    for j in range(n + 1)
                ),
            )
    assert margin >= 0, (t, float(F(margin, scale**2)))
    return F(margin, scale**2)


def check():
    previous = F(0)
    m = []
    for t in plans:
        m.append(trial(t, previous))
        previous = t
    print(len(m), float(min(m)))


if __name__ == "__main__":
    check()

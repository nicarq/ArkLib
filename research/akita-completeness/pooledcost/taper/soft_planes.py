from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, floor, isqrt

from rowbounds import Q

SIZE = 1 << 32
D = SIZE // 128
N = 512
WAVE = 32768
UNIT = 10**10
TAIL = 1024
PI = 3141592653589793238
TEN = 10**18
PART = F(85, 2)
BANDS = 4


def verify():
    def small(x, k):
        return sum(F((-1) ** j, (2 * j + 1) * x ** (2 * j + 1)) for j in range(k))

    assert PI < TEN * (16 * small(5, 20) - 4 * small(239, 21))
    assert TEN * (16 * small(5, 21) - 4 * small(239, 20)) < PI + 1
    assert 2 * UNIT * (F(1, TEN) + F(8, 5) ** 21 / factorial(21)) < 1
    assert SIZE - Q == 99 and 128 * D == SIZE
    theta = F(22 * (TAIL + 1), 7 * Q)
    assert F(3141, 1000) * (1 - theta**2 / 6) > F(314, 100)
    assert F(22 * (TAIL + 1) * 99, 7 * Q * 128) < F(1, 10**6)


@cache
def first(x):
    assert 0 <= 2 * x <= WAVE
    den = WAVE * TEN
    f = factorial(19)
    y = PI * x
    p = 0
    for j in reversed(range(10)):
        p = p * y * y + (-1) ** j * (f // factorial(2 * j + 1)) * den ** (18 - 2 * j)
    return (p * y * UNIT) // (den**19 * f)


def sine(x):
    v = x % (2 * WAVE)
    y = v % WAVE
    return (1 if v < WAVE else -1) * first(min(y, WAVE - y))


def amplitudes(data):
    n = len(data)
    assert WAVE % n == 0
    t = 2 * WAVE // n
    error = 2 * sum(map(abs, data))
    for m in range(n):
        a = b = 0
        for j, x in enumerate(data):
            a += x * sine(t * m * j)
            b += x * sine(t * m * j + WAVE // 2)
        yield F(isqrt((abs(a) + error) ** 2 + (abs(b) + error) ** 2) + 1, 2 * UNIT * n)


def digit(j):
    return 2 * (j % 16 - 8) ** 2 - 43


@cache
def ramp(offset):
    assert 0 <= offset < 256
    value = 0
    for n in range(-TAIL, TAIL + 1):
        t = abs(offset - 256 * n)
        if not t:
            value += UNIT
            continue
        a = abs(sine(t)) + 2 + UNIT // 10**6
        b = abs(sine(127 * t)) + 2 + UNIT // 10**6
        num = a * b * 128 * (256 * 100) ** 2
        den = UNIT * (314 * t) ** 2
        value += min(UNIT, (num + den - 1) // den)
    return F(value, UNIT) + F(64, TAIL - 1)


def tapered(h):
    assert h in (1, 16)
    p = 16 * h
    vals = [digit(i // h) for i in range(p)]
    costs = [ramp((j * Q % p) * (256 // p)) for j in range(p)]
    norm = PART + sum(x * y for x, y in zip(amplitudes(vals), costs, strict=True))
    moments = [0] * (BANDS + 1)
    for i, j, a, b in ((0, D, 1, 1), (D, Q - D, 0, D), (Q - D, Q, -1, Q - 1)):
        for r, v in enumerate(vals):
            x = i + (r - i - 99) % p
            size = max(0, (j - x + p - 1) // p)
            alpha = 85 * D + (v - 85) * (a * x + b)
            beta = (v - 85) * a * p
            add(moments, size, alpha, beta)
    return norm, normalize(moments, 2 * D)


def nodes(h):
    assert h >= 256 and h % 32 == 0
    gap = h // 32
    values = []
    for j in range(N):
        left = ((j - 1) * gap - 50) // h
        right = ((j + 1) * gap + 50) // h
        values.append(max(digit(i) for i in range(left, right + 1)))
    return tuple(values)


@cache
def interpolated(data):
    moments = [0] * (BANDS + 1)
    for j, a in enumerate(data):
        b = data[(j + 1) % N]
        start = (j * Q + N - 1) // N
        stop = ((j + 1) * Q + N - 1) // N
        add(moments, stop - start, Q * a + (N * start - j * Q) * (b - a), N * (b - a))
    return sum(amplitudes(data)), normalize(moments, 2 * Q)


def add(total, n, a, b):
    powers = [n]
    for k in range(1, BANDS + 1):
        x = n ** (k + 1) - sum(comb(k + 1, j) * y for j, y in enumerate(powers))
        v, r = divmod(x, k + 1)
        assert not r
        powers.append(v)
    for k in range(BANDS + 1):
        total[k] += sum(
            comb(k, j) * a ** (k - j) * b**j * powers[j] for j in range(k + 1)
        )


def normalize(m, d):
    assert m[0] == Q
    return tuple(F(x, Q * d**i) for i, x in enumerate(m))


def plus(a, b):
    return tuple(
        sum(comb(n, j) * a[j] * b[n - j] for j in range(n + 1))
        for n in range(BANDS + 1)
    )


def scale(m, t):
    return tuple(z * t**k for k, z in enumerate(m))


@cache
def plane(level):
    assert 0 <= level < 8
    h = 16**level
    v, m = tapered(h) if level < 2 else interpolated(nodes(h))
    twice = plus(m, scale(m, 2))
    total = plus(twice, plus(scale(m, 2), scale(m, 2)))
    for _ in range(4):
        total = plus(total, total)
    return v * F(224, 400), scale(total, F(2, 400))


def main():
    verify()
    assert Q % 2 == 1 and 49 * SIZE <= 50 * Q and 99 * Q - 49 * SIZE <= 50 * Q
    assert WAVE == 128 * 256
    assert all(nodes(h) == nodes(4096) for h in (16**j for j in range(3, 8)))
    print("plane, norm upper in thousandths, moment lower and upper in millionths")
    for j in range(8):
        norm, m = plane(j)
        assert m[0] == 1 and norm < 160
        print(
            j,
            ceil(norm * 1000),
            *(f"{floor(x * 10**6)}:{ceil(x * 10**6)}" for x in m[1:]),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

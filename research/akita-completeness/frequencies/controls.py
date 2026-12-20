from fractions import Fraction
from itertools import product

import numpy as np

from spectrum import B, N, S, q, tables


def check_tables():
    raw = tables()
    sine = np.frombuffer(raw, dtype=np.int64, count=2 * N)
    stage = np.frombuffer(raw, dtype=np.uint32, offset=16 * N)
    step, digit, reciprocal = np.split(stage, 3)
    k = np.arange(2 * N)
    assert np.max(abs(np.sin(np.pi * k / N) - sine / B)) <= 2 / B
    for num in (0.01, 0.5, 0.99):
        x = (np.arange(N // 2) + num) / N
        u = np.exp(2j * np.pi * x)
        target = abs((1 - u**99) / (1 - u))
        a = np.arange(16)
        val = abs(np.polyval((a * (16 - a))[::-1], u)) * np.sin(np.pi * x)
        assert np.all(target <= step / S)
        assert np.all(val <= digit / S)
        assert np.all(x / np.sin(np.pi * x) <= reciprocal / (1 << 18) + 1e-14)
    print(
        "table checks",
        len(sine),
        "sine samples and",
        3 * N // 2,
        "interior points per bound",
    )


def short_polynomial(h, gap):
    p = 16 * h
    row = [0] * (p + gap)
    for i in range(p):
        a = i // h
        v = a * (a - 16)
        row[i] += v
        row[i + gap] -= v
    for i in range(gap):
        a = i // h % 16
        v = a * (a - 16)
        row[i] -= v
        row[i + p] += v
    return row


def coefficient_identity(digits, gap, j):
    length = 16**digits - gap
    p = 16 ** (j + 1)
    values = np.arange(gap, length + gap) // (p // 16) % 16
    data = values * (values - 16)
    reduced = data - np.roll(data, p)
    poly = np.zeros(length, dtype=np.int64)
    for i, v in enumerate(short_polynomial(p // 16, gap)):
        poly[(i - gap) % length] += v
    assert np.array_equal(poly, reduced)


def digit_counts():
    count = 0
    for digits in range(2, 6):
        for gap in (1, 17, 99):
            for j in range(digits):
                coefficient_identity(digits, gap, j)
                count += 1
    print("integer coefficient checks against complete digit arrays", count)
    for h in (1, 16):
        a = short_polynomial(h, 99)
        mass = sum(map(abs, a))
        curve = sum(k * k * abs(v) for k, v in enumerate(a))
        assert mass * B < 2**51
        assert mass <= 2 * 64 * 355 and curve <= 354**2 * mass
        print("small period", 16 * h, "mass", mass, "curvature sum", curve)


def term(k, j):
    h = 16**j
    p = 16 * h
    x = k / q
    y = (k * h % q) / q
    r = (k * p % q) / q
    b = np.arange(16)
    if j < 2:
        c = short_polynomial(h, 99)
        z = np.exp(2j * np.pi * x)
        numerator = abs(np.polyval(c[::-1], z)) / 2
    else:
        numerator = abs(
            np.sum(b * (b - 16) * np.exp(2j * np.pi * b * y)) * np.sin(np.pi * y)
        )
        numerator *= abs(np.sin(99 * np.pi * x) / np.sin(np.pi * x))
    denominator = q * np.sin(np.pi * r)
    return numerator / denominator


def point_checks():
    points = {1, 2, 3, q // 2, q // 2 - 1}
    for j in range(8):
        p = 16 ** (j + 1)
        for k in (1, 2, 3, 127, 128, 129, 256, 4096, 65537):
            i = pow(p, -1, q) * k % q
            points.add(min(i, q - i))
    raw = tables()
    step, digit, reciprocal = np.split(
        np.frombuffer(raw, dtype=np.uint32, offset=16 * N), 3
    )
    tests = 0
    for k, j in product(sorted(points), range(2, 8)):
        x = k * 16**j % q
        y = 16 * x % q
        denominator = min(y, q - y)
        u = int(step[N * k // q]) * int(digit[N * min(x, q - x) // q])
        v = int(reciprocal[N * denominator // q])
        upper = Fraction(-(-u * v // denominator), 1 << 46)
        assert term(k, j) <= float(upper) * (1 + 1e-6)
        tests += 1
    print("positive frequencies near cell boundaries and poles", tests)


if __name__ == "__main__":
    check_tables()
    digit_counts()
    point_checks()

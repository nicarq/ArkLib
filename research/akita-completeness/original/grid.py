"""Arithmetic for the affine-fiber image bound. Independent digits only on the comparison grid."""

from fractions import Fraction as Q
from math import ceil, factorial

MODULUS = 2**32 - 99
UNIT = 10**32
IMAGE = (
    ("L3", 300, 16, 8, 0, 85, 377644800, 272007, 709, 11828502),
    ("L4", 96, 32, 6, 776026197, 341, 1409571072, 531255, 365, 11587041),
    ("L5", 56, 64, 5, 1457283367, 1365, 10883273856, 1489881, 131, 22894820),
    ("T", 56, 64, 5, 1135350370, 1365, 10883273856, 1489881, 131, 22894820),
)


def mul(a, b):
    return -(-a * b // UNIT)


def power(x, n):
    y = UNIT
    while n:
        if n & 1:
            y = mul(y, x)
        x, n = mul(x, x), n // 2
    return y


def exp_upper(x):
    assert 0 <= x <= 1
    s = sum(x**i / factorial(i) for i in range(24))
    return ceil(UNIT * (s + 2 * x**24 / factorial(24)))


def moments(xs):
    m = Q(sum(xs), len(xs))
    return m, sum((x - m) ** 2 for x in xs) / len(xs), max(abs(x - m) for x in xs)


def mgf(xs, t):
    return -(-sum(exp_upper(t * x) for x in xs) // len(xs))


def check(row):
    name, n, base, planes, cap, b, V, d, step, bound = row
    low = [x * x for x in range(-base // 2, base // 2)]
    top = [0, 1, 1, 4] if base != 16 else [0]
    assert base**planes * len(top) == 2**32
    a, v, c = moments(low)
    j, w, k = moments(top)
    assert 2 * max(c, k) == b
    assert n * 416 * (planes * v + w) == V
    m = n * 224 * (planes * a + j)
    assert m.denominator == 1
    assert d * d >= 96 * (2 * V + Q(2 * b * d, 3))
    assert (d - 1) ** 2 < 96 * (2 * V + Q(2 * b * (d - 1), 3))
    density = power(ceil(UNIT * Q(2**32, MODULUS)), 128 * n)
    bern = density
    lowexp = sum(Q(96) ** i / factorial(i) for i in range(201))
    assert Q(bern * 2**138, UNIT) < lowexp
    t = Q(step, 10**6)
    mg = UNIT
    for weight, ct in ((1, 32 * n), (2, 96 * n)):
        word = mul(power(mgf(low, t * weight), planes), mgf(top, t * weight))
        mg = mul(mg, power(word, ct))
    assert t * bound > 96
    exponent = t * bound - 96
    steps = ceil(exponent)
    unit = exponent / steps
    lower = sum(unit**i / factorial(i) for i in range(21))
    ratio = UNIT
    for _ in range(steps):
        ratio = (ratio * lower) // 1
    assert mg < ratio
    print(
        name,
        "mean",
        m,
        "Bernstein",
        m + d,
        "grid",
        bound,
        "remainder at cap/31",
        cap // 31 - bound if cap else "n/a",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for row in IMAGE:
        check(row)

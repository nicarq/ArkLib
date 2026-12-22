from itertools import product
from fractions import Fraction as Q
from functools import cache
from math import isqrt, ceil

if not __debug__:
    raise RuntimeError("Assertions required")
SCALE = 10**28
M = 10**6


@cache
def cos(t):
    t %= 256
    if t > 128:
        return cos(256 - t)
    if t > 64:
        return -cos(128 - t)
    if t == 64:
        return 0
    if t == 0:
        return SCALE
    return isqrt((SCALE + cos(2 * t)) * SCALE // 2)


def up(x):
    return -(-x // SCALE)


@cache
def exponential(q):
    if q <= 0:
        return SCALE, SCALE
    a = SCALE - ceil(SCALE * q / 2**50)
    b = ceil(SCALE / (1 + q / 2**50))
    for _ in range(50):
        a = a * a // SCALE
        b = up(b * b)
    return a, b


def steps():
    modes = []
    for a, b in product(range(1, 9), range(5)):
        if b > a or a + b > 8:
            continue
        v = 10000
        for x, y in product(range(17), range(-16, 17)):
            if not x and not y:
                continue
            diff = 2 * SCALE - abs(cos(a * x + b * y)) - abs(cos(a * y - b * x)) - 16
            v = min(v, 245000 * diff // ((x * x + y * y) * SCALE))
        if v <= 10:
            continue
        w = 0
        if a + b < 4:
            for i in range(1, 16 * (a + b) + 1):
                while (
                    exponential(Q(i * i * w, 246000 * (a * a + b * b)))[1] > cos(i) - 8
                ):
                    w += 1
        modes.append((a, b, v, w))
    return sorted(modes, key=lambda m: (m[0] + m[1], m[1]))


def residues(modes):
    middle = [0] * 256
    for x, y in product(range(-8, 8), repeat=2):
        middle[(x + 16 * y) % 256] = y * y
    for i in range(129):
        for j in range(i + 1):
            f = [
                (cos(a * i) * cos(b * j) + cos(a * j) * cos(b * i)) // (2 * SCALE)
                for a, b, _, _ in modes
            ]
            x, y = max(
                [
                    (middle[i] + middle[j], middle[-i] + middle[-j]),
                    (middle[i] + middle[-j], middle[-i] + middle[j]),
                ],
                key=lambda p: max(p),
            )
            yield x, y, f


HIGH = 10**42


@cache
def bounds(t):
    t %= 256
    if t > 128:
        return bounds(256 - t)
    if t > 64:
        lo, hi = bounds(128 - t)
        return -hi, -lo
    if t == 64:
        return 0, 0
    if not t:
        return HIGH, HIGH
    lo, hi = bounds(2 * t)
    return isqrt((HIGH + lo) * HIGH // 2), isqrt((HIGH + hi) * HIGH // 2) + 1


def directed():
    maximum = max(abs(cos(t) * HIGH - x * SCALE) for t in range(256) for x in bounds(t))
    assert maximum < 6 * HIGH
    print("cosine error in thousandths of one unit", ceil(Q(1000 * maximum, HIGH)))

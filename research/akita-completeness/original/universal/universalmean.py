import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import CYL, MASS, P, cos_range, exp_up

assert __debug__
x = range(256)


def y(i):
    return (((i + 8) // 16 + 8) % 16 - 8) ** 2


def coefficient(h):
    return tuple(sum(y(i) * cos_range(4 * i * h)[j] for i in x) for j in range(2))


assert sum(y(i) for i in x) == 256 * Q(43, 2)
assert coefficient(128) == (0, 0)
assert coefficient(3)[1] < 0
assert coefficient(1)[1] < -13 * 256 * P
H = range(2, 128)
amps = [0 if h == 3 else max(-coefficient(h)[0], coefficient(h)[1]) for h in H]


def abs_upper(a, h):
    l, u = cos_range(4 * a * h)
    return max(-l, u)


def log_upper(a):
    z = Q(P - cos_range(4 * a)[0], P)
    assert 0 <= z < 1
    value = sum(z**j / j for j in range(1, 17)) + z**17 / (17 * (1 - z))
    return ceil(P * value)


cost = [log_upper(a) for a in range(17)]
assert all(3320 * cost[a] >= a * a * P for a in range(17))


@cache
def exponent(a, b, h):
    if b < 0:
        return Q(P - max(3 * P // 4, abs_upper(a, h)), cost[a])
    v, w = cos_range(4 * a * h), cos_range(4 * b * h)
    B = max(3 * P // 2, -v[0] - w[0], v[1] + w[1])
    C = abs_upper(a, h) * abs_upper(b, h)
    p = max((B + 1) // 2, isqrt(P * P + B * P + C - 1) + 1 - P)
    assert 3 * P // 4 <= p <= P and 2 * p >= B and 2 * P * p + p * p >= B * P + C
    return Q(2 * (P - p), cost[a] + cost[b])


def validate(a, b, limit):
    step = Q(1, 8)
    powers = [exp_up(-step * exponent(a, b, h)) for h in H]
    values = [P] * len(powers)
    for j in range(113):
        if j >= 3:
            first = 0 if j == 112 else -(26 * P * P // exp_up((j + 1) * step))
            total = sum(u * v for u, v in zip(amps, values))
            assert (
                total * 100 <= (limit - 2150) * 128 * P * P - 100 * first * 128 * P
            ), (a, b, j, total / (128 * P * P), first / P)
        values = [(u * v + P - 1) // P for u, v in zip(values, powers)]


for a in range(1, 17):
    validate(a, -1, 2217 if a <= 8 else 2430)
    for b in range(a + 1):
        if a + b <= 16 and (a + b) % 2 == 0:
            validate(a, b, 2217)
loss = Q()
for n, k, f, m in CYL[:6]:
    assert 3 * (n - 2 - 2 * (k - 2)) >= 4 * (k - 1)
    p = Q(k, n)
    r = Q(239, 1000)
    assert p >= r
    loss += Q(m, MASS * 112) * ((128 - n) * (1 + p / r) + len(f) / r)
tail = Q(30 * sum(c[3] for c in CYL[6:]), MASS)
bound = Q(2217, 100) + Q(213, 100) * loss + tail * 64
assert bound < Q(2228, 100)
print(ceil(224 * bound), float(loss), float(bound))

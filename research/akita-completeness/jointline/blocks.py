from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, isqrt

S = 2**30
Q = 2**32
q = Q - 99
N = 512
M = 128
P = 16
PI_LO = F(31415926535, 10**10)


def atan_partial(den, terms):
    return sum(F((-1) ** k, (2 * k + 1) * den ** (2 * k + 1)) for k in range(terms))


@cache
def cos_upper(j, scale):
    assert 0 <= j <= scale
    x = PI_LO * j / scale
    return ceil(S * sum((-1) ** i * x ** (2 * i) / factorial(2 * i) for i in range(11)))


def root_upper(value, degree):
    assert 0 <= value <= 1
    left, right = 0, S
    while left + 1 < right:
        mid = (left + right) // 2
        if F(mid, S) ** degree >= value:
            right = mid
        else:
            left = mid
    assert F(right, S) ** degree >= value
    return F(right, S)


def sine_lower(j, scale):
    assert 0 < 2 * j <= scale
    x = PI_LO * j / scale
    return sum((-1) ** i * x ** (2 * i + 1) / factorial(2 * i + 1) for i in range(8))


def length_bounds(i):
    return [
        ceil(F(sum(cos_upper(abs(2 * j - d + 1) * i, 16 * N) for j in range(d)), 16))
        for d in range(17)
    ]


def phase_envelope(lengths, c):
    assert 0 <= c <= S
    best = 0
    for j in range(9):
        a, b = lengths[j], lengths[16 - j]
        assert min(a, b) >= 0
        mag = isqrt(a * a + b * b + (2 * a * b * c + S - 1) // S) + 1
        best = max(best, (9 * mag + a + b + 9) // 10)
    return min(S, best)


def near_low():
    grid = [max(0, cos_upper(j, M)) for j in range(M)]
    total = 0
    for i in range(N):
        lengths = length_bounds(i)
        total += sum(phase_envelope(lengths, c) ** P for c in grid)
    return F(total, S**P) * (F(1, 8 * N) + F(2, q)) * (F(1, M) + F(2, q))


def far():
    bound = sum(
        F(ceil(S**2 * (1 / (8 * sine_lower(i, 1024))) ** P), S**2)
        for i in range(64, 512)
    ) * (F(1, 512) + F(2, q))
    return F(ceil(S * bound), S)


def aligned_bound():
    assert PI_LO < 16 * atan_partial(5, 10) - 4 * atan_partial(239, 3)
    assert 16 * atan_partial(5, 11) - 4 * atan_partial(239, 4) < F(16, 5)
    g = F(
        sum((-1) ** k * comb(16, k) * comb(56 - 8 * k + 15, 15) for k in range(8)),
        8**16,
    )
    tail = far()
    near = near_low()
    two = g * near + (2 * g + tail) * tail
    top = root_upper(g + tail, 8)
    low = root_upper(two**3, 16)
    eta = F(Q, q) * 4 * low * (top + F(2, 256)) + F(198, q)
    for name, x in [
        ("central", g),
        ("far", tail),
        ("near low", near),
        ("two digits", two),
        ("three blocks", low),
        ("top product", top),
        ("aligned", eta),
    ]:
        print(name, "upper trillionths", ceil(10**12 * x))
    assert q < 4**16
    assert eta < F(19, 25)
    return eta


def choices():
    labels = 42 * 2**43 * 2**58
    assert 2048 * (q - 1) < 2**43
    assert labels * 2 ** (8 * 105) * F(19, 25) ** (4 * 600) < 1
    print("600 aligned pivots, mean below 2^-105")


if __name__ == "__main__":
    aligned_bound()
    choices()

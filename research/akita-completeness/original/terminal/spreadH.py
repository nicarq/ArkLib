from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, isqrt, log

from law import exp

assert __debug__
K_MAX = 11 * 31**2
N = 108
C = F("5.25") / 7727150 * F(5, 8) ** 2
VM = 2890
VL = 22 * 112
VE = 13
F4 = 57750000
RM = 886
RE = 60


def facts():
    assert 112 * (F("21.25") + F("1.4")) + 353 < VM
    assert 114 * (F("5.224") * F(".993612") ** 464 + 28 * F(".993612") ** 1364) < 31
    assert 114 * F("7.5") + 31 == RM
    assert F(".52") * 114 < RE
    assert 54**2 >= VM and 50**2 >= VL and (54 + F(50, 16)) ** 2 < 256 * VE
    assert F(11, 5) * 26250000 == F4
    a, b, d = F(6, 5), F(5, 3), F(-79, 20)
    u = -6 - a * (b * b + 2 * d)
    v = -16 - 2 * a * b * d
    w = 19 - a * d * d
    assert 2 * a * b == 4 and u > 0 and v * v < 4 * u * w
    cells = [
        [(k, d) for k in range(1024) for d in range(3) if (3 * k + d) % 512 == j]
        for j in range(512)
    ]
    for group in cells:
        assert len({k for k, _ in group}) == 6
        assert sorted(d for _, d in group) == [0, 0, 1, 1, 2, 2]


def convolution(x, y):
    return [
        sum(comb(i, j) * x[j] * y[i - j] for j in range(i + 1)) for i in range(len(x))
    ]


@cache
def angular():
    m = [1, 0, VM, isqrt(VM * F4) + 1] + [
        F4 * RM ** (j - 4) for j in range(4, 2 * N + 1)
    ]
    e = [1, 0] + [4 * VE * (2 * RE) ** (j - 2) for j in range(2, 2 * N + 1)]
    z = convolution(convolution(m, m), e)
    return [F(z[2 * i] * factorial(i), factorial(2 * i)) for i in range(N + 1)]


def moment(rate, k):
    q = 3 * rate
    d = 1 - 4 * q * C * (VL + 2 * F("42.5") * 112 * k / 65536)
    assert d > 0
    h = 4 * q * C / d
    r = h * (2 * RM + 2 * RE) ** 2
    assert r < 4 * N + 2
    total = sum(a * h**i for i, a in enumerate(angular()))
    tail = r**N * F(factorial(N), factorial(2 * N)) * r / (4 * N + 2 - r)
    return (total + tail) / d


def vertex(rate, k):
    m = moment(rate, k)
    l = F(ceil(5120000 * log(float(m)) / (3 * float(rate))) + 1, 10000)
    assert m < exp(3 * rate * l / 512, False)
    return l


def average(rate, a, b):
    u = rate * (b - a) / K_MAX
    v = F(".0165")
    h = 830
    assert 0 < u < v < 1 / F("33.6")
    excess = 64 * u / (v - u) / (1 - F("33.6") * v) ** 11 / exp(v * h, False)
    return (1 + excess) * exp(u * h, True) * F("1.01") ** 2


def check(rate, target):
    rate = F(rate)
    a, b = [vertex(rate, k) for k in [0, K_MAX]]
    avg = average(rate, a, b)
    print(float(rate), float(a), float(b), float(a) + log(float(avg)) / float(rate))
    assert avg < exp(rate * (F(target) - a), False)


if __name__ == "__main__":
    facts()
    for l, t in [
        ("1", "3.06"),
        ("1.5", "3.08"),
        ("2", "3.11"),
        ("2.5", "3.15"),
        ("3", "3.21"),
        ("3.25", "3.24"),
        ("3.5", "3.29"),
        ("3.75", "3.35"),
        ("4", "3.43"),
        ("4.5", "3.73"),
        ("5", "4.50"),
    ]:
        check(l, t)

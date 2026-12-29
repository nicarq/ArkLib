from fractions import Fraction as Q
from math import factorial, isqrt

assert __debug__


def exp_up(x):
    assert x >= 0
    y = x / 512
    assert y < 1
    a = 1
    for k in range(1, 24):
        a = 1 + a * y / (24 - k)
    return (a + y**24 / factorial(24) * Q(25, 24)) ** 512


def exp_low(x):
    y = x / 64
    a = 1
    for k in range(1, 18):
        a = 1 + a * y / (18 - k)
    return a**64


def check():
    q = 4294967197
    density = Q(1 << 32, q) ** 2048
    assert density < Q(1001, 1000)
    for k, u, b in ((0, 100, 22500), (64, 43, 62500)):
        t = Q(u, 10**6)
        r = 1 - 4760 * t
        if k == 0:
            v = 1 / (r**128 * exp_low(t * 128 * (b - 3584 / r)))
        else:
            v = (
                factorial(k)
                * exp_up(t * 128 * 3584 / r)
                / ((b * 128 * t) ** k * r**128)
            )
        assert v < Q(1, 2**161)
    assert density * 109 * (Q(64, 2**161) + Q(1, 2**152)) + Q(1, 2**320) + Q(
        101, 100
    ) * Q(1, 2**149) < Q(1, 2**144)
    assert Q(105, 1) > 149 * Q(694, 1000)
    assert exp_low(Q(694, 1000)) > 2
    assert exp_low(Q(5, 2)) > 12
    assert 11 * Q(1, 12) < 1


def high(energy):
    n = isqrt(energy) + 1
    m = 136 * 22
    return ((n + m) ** 2 + 65535) // 65536


def bound(T, L):
    r = Q(11, 12)
    return -(-Q(21, 40) * (105 * L + Q(5, 4) * T) / r // 1)


def gram(a, e=0, last=False):
    return Q(224 * (687165 * a + last * 128 * 14336), 512), Q(
        (22500 * a + 40000 * e + last * 917504), 2
    )


if __name__ == "__main__":
    check()
    for a, e in [(1, 0), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (109, 0), (109, 8)]:
        for last in (False, True):
            T, L = gram(a, e, last)
            R = bound(T, L)
            print(a, e, int(last), R, high(R))
